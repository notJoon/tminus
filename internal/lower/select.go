package lower

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

type syntaxVisitor func(ast.Node) ast.Visitor

func (v syntaxVisitor) Visit(node ast.Node) ast.Visitor {
	if node == nil {
		return nil
	}
	return v(node)
}

type specSelection struct {
	declTypes   []types.Type
	stepCallees []*types.Func
	pre, post   []*frontend.Predicate
	contracts   map[*types.Func][]*frontend.Predicate
	postSymbols map[string]bool
	paths       map[string]resolvedPath
	symbols     map[string]bool
	reserved    map[string]bool // All predicate symbols, including contract-local binders.
}

// Selection lists source declarations and their required initializers in execution order.
type Selection struct {
	tables          map[types.Object]*ast.CompositeLit
	opaqueError     *types.Named
	mayWrap         bool
	targets         map[types.Type]*types.Func
	contexts        map[types.Object]*frontend.TypedPackage
	root            *types.Func
	rootMode        rootMode
	contractIDs     map[*types.Func]*ir.ContractID
	contractTargets []string
	methods         methodUses
	worlds          worldCache
	usesInterfaces  bool
	specs           []specSelection
	fields          fieldUses
	bodies          map[types.Object]bool
	Decls           []types.Object
	InitOrder       []*types.Initializer
	nodes           map[types.Object]ast.Node
}

type selector struct {
	instances    map[*types.Func][]specialization
	pkg          *frontend.TypedPackage
	sel          Selection
	initFuncs    []types.Object
	initializers map[types.Object]*types.Initializer
	all          map[types.Object]bool
	externs      map[string]*types.Func
	contracts    map[string]*types.Func
	expand       []func() (bool, error)
}

// Select follows each spec's dependencies before merging its declarations into the suite.
func Select(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (Selection, error) {
	return selectRoots(pkg, suite, nil, rootNone)
}

func selectRoots(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec, root *types.Func, mode rootMode) (Selection, error) {
	explicit, explicitNames, err := configuredWorld(pkg, suite)
	if err != nil {
		return Selection{}, err
	}
	s := &selector{
		instances: map[*types.Func][]specialization{},
		pkg:       pkg,
		sel: Selection{
			tables:      map[types.Object]*ast.CompositeLit{},
			targets:     map[types.Type]*types.Func{},
			contexts:    map[types.Object]*frontend.TypedPackage{},
			root:        root,
			rootMode:    mode,
			contractIDs: map[*types.Func]*ir.ContractID{},
			methods:     methodUses{},
			worlds:      worldCache{explicit: explicit, inferred: map[types.Type]inferredWorld{}},
			fields:      fieldUses{},
			bodies:      map[types.Object]bool{},
			nodes:       map[types.Object]ast.Node{},
		},
		initializers: map[types.Object]*types.Initializer{},
		all:          map[types.Object]bool{},
		contracts:    map[string]*types.Func{},
	}
	s.indexPackage()

	for i := range suite.Specs {
		if err := s.selectSpec(&suite.Specs[i], explicitNames, root); err != nil {
			return Selection{}, err
		}
	}
	for {
		changed := false
		for _, step := range s.expand {
			added, err := step()
			if err != nil {
				return Selection{}, err
			}
			changed = changed || added
		}
		if !changed {
			break
		}
	}

	for obj := range s.all {
		s.sel.Decls = append(s.sel.Decls, obj)
	}
	slices.SortFunc(s.sel.Decls, func(a, b types.Object) int {
		return cmp.Or(cmp.Compare(a.Pos(), b.Pos()), strings.Compare(a.Name(), b.Name()))
	})
	for _, init := range pkg.Info.InitOrder {
		if s.all[init.Lhs[0]] {
			s.sel.InitOrder = append(s.sel.InitOrder, init)
		}
	}
	for st, projection := range s.sel.fields {
		for i, v := range projection {
			if v >= 0 {
				s.recordType(st.Field(i).Type())
			}
		}
	}
	s.sel.fields.finish()
	s.sel.contractTargets = slices.Sorted(maps.Keys(s.contracts))
	for i, name := range s.sel.contractTargets {
		id := ir.ContractID(i)
		s.sel.contractIDs[s.contracts[name]] = &id
	}
	return s.sel, nil
}

func (s *selector) recordType(t types.Type) {
	if t != nil && types.IsInterface(t) {
		s.sel.usesInterfaces = true
	}
}

func (s *selector) indexPackage() {
	info := s.pkg.Info
	for _, file := range s.pkg.Files {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				obj := info.Defs[d.Name]
				s.sel.nodes[obj] = d
				if d.Recv == nil && d.Name.Name == "init" {
					s.initFuncs = append(s.initFuncs, obj)
				}
			case *ast.GenDecl:
				var constValues []ast.Expr
				for _, sp := range d.Specs {
					switch sp := sp.(type) {
					case *ast.TypeSpec:
						s.sel.nodes[info.Defs[sp.Name]] = sp
					case *ast.ValueSpec:
						switch d.Tok {
						case token.CONST:
							if len(sp.Values) > 0 {
								constValues = sp.Values
							}
							for i, name := range sp.Names {
								s.sel.nodes[info.Defs[name]] = constValues[i]
							}
						case token.VAR:
							for _, name := range sp.Names {
								s.sel.nodes[info.Defs[name]] = sp.Type
							}
						}
					}
				}
			}
		}
	}
	for _, init := range info.InitOrder {
		for _, v := range init.Lhs {
			s.initializers[v] = init
		}
	}
}

func (s *selector) resolveOpaques(spec *frontend.VerificationSpec) (map[types.Object]bool, error) {
	opaque := map[types.Object]bool{}
	for _, group := range []struct {
		names    []string
		field    string
		snapshot bool
	}{{spec.Opaque, "opaque", false}, {spec.OpaqueFunction, "opaque_function", true}} {
		for i, name := range group.names {
			f := resolveCall(s.pkg, name)
			where := fmt.Sprintf("spec %s %s[%d]", spec.ID, group.field, i)
			if f == nil || f.Pkg() != s.pkg.Pkg || name != LocalFuncName(f) || s.sel.nodes[f] == nil {
				return nil, fmt.Errorf("%s: unknown opaque function %q", where, name)
			}
			if opaque[f] {
				return nil, fmt.Errorf("%s: duplicate opaque target %q", where, name)
			}
			opaque[f] = true
			if !group.snapshot {
				continue
			}
			sig := f.Type().(*types.Signature)
			for arg := range sig.Params().Variables() {
				if err := s.sel.fields.functionInput(arg.Type(), map[types.Type]bool{}); err != nil {
					return nil, fmt.Errorf("%s: %s parameter %s: %w", where, name, arg.Name(), err)
				}
			}
			if r := sig.Recv(); r != nil {
				if err := s.sel.fields.functionInput(r.Type(), map[types.Type]bool{}); err != nil {
					return nil, fmt.Errorf("%s: %s receiver: %w", where, name, err)
				}
			}
		}
	}
	return opaque, nil
}

// specSelector tracks per-spec reachable declarations so a skip_init spec does not
// suppress package init functions for a later spec that touches the same global.
type specSelector struct {
	*selector
	pkg          *frontend.TypedPackage
	spec         *frontend.VerificationSpec
	selected     specSelection
	opaque       map[types.Object]bool
	marked       map[*types.Func]bool
	seen         map[types.Object]bool
	calls        map[*ast.SelectorExpr]*types.Selection
	pendingTypes []types.Type
	byGlobal     map[types.Object][]types.Object
	err          error
}

func (s *selector) selectSpec(spec *frontend.VerificationSpec, explicitNames []*types.TypeName, root *types.Func) error {
	selected, err := s.selectPredicates(spec)
	if err != nil {
		return err
	}
	opaque, err := s.resolveOpaques(spec)
	if err != nil {
		return err
	}

	ss := &specSelector{
		selector: s,
		pkg:      s.pkg,
		spec:     spec,
		selected: selected,
		opaque:   opaque,
		marked:   map[*types.Func]bool{},
		seen:     map[types.Object]bool{},
		calls:    map[*ast.SelectorExpr]*types.Selection{},
	}

	if root != nil {
		if s.sel.rootMode == rootHarness {
			for _, p := range scanParams(root) {
				if err := s.sel.fields.functionInput(p.Type(), map[types.Type]bool{}); err != nil {
					return err
				}
			}
		}
		ss.visit(root)
	}
	for _, name := range explicitNames {
		ss.visit(name)
	}
	decls := make(map[string]types.Type, len(spec.Decls))
	ss.selected.declTypes = make([]types.Type, len(spec.Decls))
	labels := []string{"pre", "post"}
	for _, step := range spec.Steps {
		if step.Snapshot != "" {
			labels = append(labels, step.Snapshot)
		}
	}
	for i, d := range spec.Decls {
		t, names, err := s.pkg.ResolveType(d.Type)
		if err != nil {
			return fmt.Errorf("spec %s decls[%d]: %w", spec.ID, i, err)
		}
		s.recordType(t)
		decls[d.Name] = t
		ss.selected.declTypes[i] = t
		for _, label := range labels {
			if ss.selected.symbols[label+"_"+d.Name] {
				s.sel.fields.whole(t)
			}
		}
		for _, name := range names {
			ss.visit(name)
		}
	}

	resolve := func(path, field string) error {
		if _, ok := ss.selected.paths[path]; ok {
			return nil
		}
		p, err := resolvePath(s.pkg, decls, s.sel.fields, path)
		if err != nil {
			return fmt.Errorf("spec %s %s: %w", spec.ID, field, err)
		}
		ss.selected.paths[path] = p
		return nil
	}
	for i, p := range spec.Observe {
		if err := resolve(p, fmt.Sprintf("observe[%d]", i)); err != nil {
			return err
		}
	}
	ss.selected.stepCallees = make([]*types.Func, len(spec.Steps))
	for i, step := range spec.Steps {
		if step.SetField != "" {
			if err := validateSupportedStep(spec.ID, i, &step); err != nil {
				return err
			}
			if err := resolve(step.SetField, fmt.Sprintf("steps[%d].set_field", i)); err != nil {
				return err
			}
		}
		if step.Call == "" {
			continue
		}
		f := resolveCall(s.pkg, step.Call)
		if f == nil || s.sel.nodes[f] == nil {
			return fmt.Errorf("spec %s steps[%d]: unknown function %q", spec.ID, i, step.Call)
		}
		ss.selected.stepCallees[i] = f
		sig := f.Type().(*types.Signature)
		ss.markContract(f)
		for j, name := range step.Returns {
			if j < sig.Results().Len() && ss.selected.symbols["post_"+name] {
				s.sel.fields.whole(sig.Results().At(j).Type())
			}
		}
		ss.visit(f)
	}
	if ss.err != nil {
		return ss.err
	}
	s.sel.specs = append(s.sel.specs, ss.selected)
	ss.mergeTypes()
	if len(ss.calls) > 0 {
		s.expand = append(s.expand, ss.expandCalls)
	}
	return nil
}

func (ss *specSelector) markContract(f *types.Func) {
	if predicates := ss.selected.contracts[f.Origin()]; len(predicates) > 0 && !ss.marked[f] {
		for _, p := range predicates {
			markContractFields(ss.sel.fields, f, p.Symbols)
		}
		ss.marked[f] = true
	}
}

func (ss *specSelector) mergeTypes() {
	ss.sel.worlds.candidates = append(ss.sel.worlds.candidates, ss.pendingTypes...)
	ss.pendingTypes = ss.pendingTypes[:0]
}

func (ss *specSelector) checkOps(n ast.Node) bool {
	if ss.err == nil {
		ss.err = checkNodeOps(ss.pkg, n)
	}
	return ss.err == nil
}

func (ss *specSelector) inspect(node ast.Node) {
	if node != nil {
		ast.Walk(syntaxVisitor(ss.visitLive), node)
	}
}

// Folded operands contribute operators and constant dependencies, but
// their types and unevaluated calls do not enter the interface world.
func (ss *specSelector) visitFolded(n ast.Node) ast.Visitor {
	if !ss.checkOps(n) {
		return nil
	}
	if id, ok := n.(*ast.Ident); ok {
		if c, ok := ss.pkg.Info.Uses[id].(*types.Const); ok {
			ss.visit(c)
		}
	}
	return syntaxVisitor(ss.visitFolded)
}

func (ss *specSelector) visitLive(n ast.Node) ast.Visitor {
	if !ss.checkOps(n) {
		return nil
	}
	info := ss.pkg.Info
	if e, ok := n.(ast.Expr); ok {
		ss.recordType(info.TypeOf(e))
		if tv := info.Types[e]; tv.Value != nil {
			if id, ok := e.(*ast.Ident); ok {
				ss.visit(info.Uses[id])
			}
			if t, ok := tv.Type.(interface{ Obj() *types.TypeName }); ok {
				ss.visit(t.Obj())
			}
			return syntaxVisitor(ss.visitFolded)
		}
	}
	switch n := n.(type) {
	case *ast.StructType:
		return nil
	case *ast.BinaryExpr:
		if n.Op == token.EQL || n.Op == token.NEQ {
			ss.sel.fields.whole(info.TypeOf(n.X))
			ss.sel.fields.whole(info.TypeOf(n.Y))
		}
	case *ast.SwitchStmt:
		if n.Tag != nil {
			ss.sel.fields.whole(info.TypeOf(n.Tag))
		}
	case *ast.IfStmt:
		if v := info.Types[n.Cond].Value; v != nil {
			ss.inspect(n.Init)
			ast.Walk(syntaxVisitor(ss.visitFolded), n.Cond)
			if constant.BoolVal(v) {
				ss.inspect(n.Body)
			} else {
				ss.inspect(n.Else)
			}
			return nil
		}
	case *ast.CallExpr:
		if builtinName(info, n.Fun) == "panic" && len(n.Args) == 1 {
			operands, err := panicOperands(ss.pkg, n.Args[0])
			if err != nil {
				ss.err = err
				return nil
			}
			for _, operand := range operands {
				ss.inspect(operand)
			}
			return nil
		}
		if t, ok := types.Unalias(info.TypeOf(n.Fun)).(*types.Named); ok && !info.Types[n.Fun].IsType() {
			if _, ok := t.Underlying().(*types.Signature); ok {
				ss.err = fmt.Errorf("%s: call through %s is unsupported: function values model equality only", ss.pkg.Fset.PositionFor(n.Pos(), false), t)
				return nil
			}
		}
		f, _ := calleeFunc(info, n.Fun)
		if errorConstructor(f) {
			if ss.sel.opaqueError == nil {
				ss.sel.opaqueError = opaqueErrorType()
				ss.pendingTypes = append(ss.pendingTypes, ss.sel.opaqueError)
			}
			if f.Name() == "Errorf" {
				format := info.Types[n.Args[0]].Value
				ss.sel.mayWrap = ss.sel.mayWrap || format == nil || mayWrapFormat(constant.StringVal(format))
			}
		}
		if f != nil && len(ss.spec.Contracts) > 0 {
			ss.markContract(f)
		}
	case *ast.Ident:
		obj := info.Uses[n]
		if f, ok := obj.(*types.Func); ok && ss.sel.nodes[f] != nil && f.Type().(*types.Signature).TypeParams().Len() > 0 {
			if inst, ok := info.Instances[n]; ok {
				concrete, err := ss.specialize(f, inst)
				if err != nil {
					ss.err = err
					return nil
				}
				obj = concrete
				ss.sel.targets[inst.Type] = concrete
			}
		}
		ss.visit(obj)
		// Only a specialization reading the table needs its initializer's type facts.
		if lit := ss.sel.tables[obj]; lit != nil && info.TypeOf(lit) == nil {
			copyTableInfo(info, ss.selector.pkg.Info, lit)
		}
	case *ast.SelectorExpr:
		if sel := info.Selections[n]; sel != nil {
			if _, ok := sel.Recv().Underlying().(*types.Interface); ok && sel.Kind() == types.MethodVal {
				ss.calls[n] = sel
				ss.sel.methods.selectMethod(sel, n)
			}
			path := sel.Index()
			if sel.Kind() != types.FieldVal {
				path = path[:len(path)-1]
			}
			ss.sel.fields.mark(sel.Recv(), path)
			ss.visit(sel.Obj())
		}
	}
	return syntaxVisitor(ss.visitLive)
}

func (ss *specSelector) visit(obj types.Object) {
	if f, ok := obj.(*types.Func); ok {
		obj = f.Origin()
	}
	node, ok := ss.sel.nodes[obj]
	if !ok || ss.seen[obj] {
		return
	}
	ss.seen[obj] = true
	caller := ss.pkg
	ss.pkg = ss.selector.pkg
	if ctx := ss.sel.contexts[obj]; ctx != nil {
		ss.pkg = ctx
	}
	defer func() { ss.pkg = caller }()
	if _, ok := obj.(*types.Const); ok {
		ast.Walk(syntaxVisitor(ss.visitFolded), node)
		return
	}
	if v, ok := obj.(*types.Var); ok {
		// The decision is package-wide, so remember rejections across specs too.
		table, decided := ss.sel.tables[v]
		if !decided {
			table = ss.constantTable(v)
			ss.sel.tables[v] = table
		}
		if table != nil {
			ss.inspect(table)
			return
		}
	}
	if !ss.all[obj] {
		ss.all[obj] = true
		if n, ok := obj.(*types.TypeName); ok && !n.IsAlias() && !types.IsInterface(n.Type()) {
			ss.pendingTypes = append(ss.pendingTypes, n.Type())
		}
	}
	if decl, ok := node.(*ast.FuncDecl); ok {
		if decl.Type.TypeParams != nil {
			ss.err = fmt.Errorf("%s: unsupported generic declaration %s", ss.pkg.Fset.PositionFor(decl.Pos(), false), decl.Name)
			return
		}
		if ss.opaque[obj] {
			ss.inspect(decl.Type)
			if decl.Recv != nil {
				ss.inspect(decl.Recv)
			}
			return
		}
		ss.sel.bodies[obj] = true
	}
	if _, typeDecl := node.(*ast.TypeSpec); !typeDecl {
		ss.inspect(node)
	}
	if init := ss.initializers[obj]; init != nil {
		for _, v := range init.Lhs {
			ss.visit(v)
		}
		ss.inspect(init.Rhs)
	}
	if _, ok := obj.(*types.Var); ok && !ss.spec.SkipInit {
		if ss.byGlobal == nil {
			ss.byGlobal = initDependencies(ss.pkg, ss.sel.nodes, ss.initFuncs, ss.opaque)
		}
		for _, f := range ss.byGlobal[obj] {
			ss.visit(f)
		}
	}
}

func (ss *specSelector) expandCalls() (bool, error) {
	count := len(ss.seen)
	for _, sel := range ss.calls {
		world, _ := ss.sel.worlds.implementors(sel.Recv())
		if open, _ := worldPolicy(world); open {
			continue
		}
		for _, t := range world {
			method, indices, _ := types.LookupFieldOrMethod(t, false, sel.Obj().Pkg(), sel.Obj().Name())
			if method == nil {
				return false, fmt.Errorf("missing method %s on %s", sel.Obj().Name(), t)
			}
			ss.sel.fields.mark(t, indices[:len(indices)-1])
			f := method.(*types.Func)
			ss.markContract(f)
			ss.visit(f)
		}
	}
	ss.mergeTypes()
	return len(ss.seen) > count, ss.err
}

func isString(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// resolveCall finds the package function "F" or method "T.M" named by a spec step.
func resolveCall(pkg *frontend.TypedPackage, call string) *types.Func {
	name, method, qualified := strings.Cut(call, ".")
	obj := pkg.Pkg.Scope().Lookup(name)
	if qualified {
		t, ok := obj.(*types.TypeName)
		if !ok {
			return nil
		}
		recv := t.Type()
		if !types.IsInterface(recv) {
			recv = types.NewPointer(recv)
		}
		obj, _, _ = types.LookupFieldOrMethod(recv, false, pkg.Pkg, method)
	}
	if f, ok := obj.(*types.Func); ok {
		return f.Origin()
	}
	return nil
}

func (s *selector) resolveContract(name string) *types.Func {
	if f := s.contracts[name]; f != nil {
		return f
	}
	if f := resolveCall(s.pkg, name); f != nil && callName(s.pkg, f) == name {
		return f
	}
	for _, imp := range s.pkg.Pkg.Imports() {
		if member, ok := strings.CutPrefix(name, imp.Path()+"."); ok {
			if f, _ := imp.Scope().Lookup(member).(*types.Func); f != nil && f.Exported() {
				return f.Origin()
			}
		}
	}
	if s.externs == nil {
		s.externs = map[string]*types.Func{}
		for _, obj := range s.pkg.Info.Uses {
			fn, ok := obj.(*types.Func)
			if !ok {
				continue
			}
			recv := fn.Signature().Recv()
			if fn.Pkg() != s.pkg.Pkg || recv != nil && types.IsInterface(recv.Type()) {
				s.externs[callName(s.pkg, fn)] = fn.Origin()
			}
		}
	}
	return s.externs[name]
}

func callName(pkg *frontend.TypedPackage, f *types.Func) string {
	if f.Pkg() != nil && f.Pkg() != pkg.Pkg {
		return f.FullName()
	}
	return LocalFuncName(f)
}

// LocalFuncName returns the package-local function or receiver-qualified method name.
func LocalFuncName(f *types.Func) string {
	if r := f.Type().(*types.Signature).Recv(); r != nil {
		t := r.Type()
		if p, ok := t.(*types.Pointer); ok {
			t = p.Elem()
		}
		return types.TypeString(t, func(*types.Package) string { return "" }) + "." + f.Name()
	}
	return f.Name()
}

func markContractFields(fields fieldUses, f *types.Func, names map[string]bool) {
	sig := f.Type().(*types.Signature)
	mark := func(v *types.Var, name string) {
		if names[name] {
			fields.whole(v.Type())
		}
	}
	offset := 0
	if r := sig.Recv(); r != nil {
		mark(r, "arg0")
		offset++
	}
	for i := range sig.Params().Len() {
		mark(sig.Params().At(i), fmt.Sprintf("arg%d", offset+i))
	}
	for i := range sig.Results().Len() {
		mark(sig.Results().At(i), fmt.Sprintf("result%d", i))
	}
}

// Index globals referenced by each init, following calls to package functions.
func initDependencies(pkg *frontend.TypedPackage, nodes map[types.Object]ast.Node, inits []types.Object, opaque map[types.Object]bool) map[types.Object][]types.Object {
	byGlobal := map[types.Object][]types.Object{}
	for _, init := range inits {
		seen := map[types.Object]bool{}
		var walk func(types.Object)
		walk = func(obj types.Object) {
			if seen[obj] || opaque[obj] {
				return
			}
			seen[obj] = true
			switch obj.(type) {
			case *types.Var:
				byGlobal[obj] = append(byGlobal[obj], init)
			case *types.Func:
				ast.Inspect(nodes[obj], func(n ast.Node) bool {
					if id, ok := n.(*ast.Ident); ok {
						if _, local := nodes[pkg.Info.Uses[id]]; local {
							walk(pkg.Info.Uses[id])
						}
					}
					return true
				})
			}
		}
		walk(init)
	}
	return byGlobal
}

// Match only directives with an unambiguous verb boundary. A malformed
// directive can consume a different number of bytes before the next percent.
var formatDirective = regexp.MustCompile(`^([-+# 0-9.*]|\[[0-9]+\])*[a-zA-Z]`)

// Only consume a percent after ordered flags, width and precision. In
// "%*+%w" the '+' is already a verb, so the next percent starts a new verb.
var percentDirective = regexp.MustCompile(`^[-+# 0]*([0-9]+|\*)?(\.([0-9]+|\*)?)?%`)

func mayWrapFormat(format string) bool {
	for {
		_, tail, ok := strings.Cut(format, "%")
		if !ok {
			return false
		}
		if percent := percentDirective.FindString(tail); percent != "" {
			format = tail[len(percent):]
			continue
		}
		directive := formatDirective.FindString(tail)
		if directive == "" {
			return strings.Contains(tail, "w")
		}
		if strings.HasSuffix(directive, "w") {
			return true
		}
		format = tail[len(directive):]
	}
}
