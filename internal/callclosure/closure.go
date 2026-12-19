package callclosure

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
)

type syntaxVisitor func(ast.Node) ast.Visitor

func (v syntaxVisitor) Visit(node ast.Node) ast.Visitor {
	if node == nil {
		return nil
	}
	return v(node)
}

// Closure owns the immutable reachability, specialization, constant-table,
// opaque-error, and interface-world facts computed before IR emission.
type Closure struct {
	callees         map[*types.Func]map[*types.Func]bool
	parents         map[*types.Func]*types.Func
	tables          map[types.Object]*ast.CompositeLit
	opaque          OpaqueErrors
	targets         map[types.Type]*types.Func
	contexts        map[types.Object]*frontend.Package
	contractIDs     map[*types.Func]*ir.ContractID
	contractTargets []string
	methods         MethodUses
	worlds          WorldCache
	usesInterfaces  bool
	specs           []SpecSelection
	fields          FieldUses
	bodies          map[types.Object]bool
	Decls           []types.Object
	InitOrder       []*types.Initializer
	nodes           map[types.Object]ast.Node
}

func (c *Closure) callPath(f *types.Func) []*types.Func {
	var path []*types.Func
	for f = f.Origin(); f != nil; f = c.parents[f] {
		path = append(path, f)
	}
	slices.Reverse(path)
	return path
}

type callPathError struct {
	err  error
	path string
}

func (e *callPathError) Error() string { return fmt.Sprintf("%s (reached via %s)", e.err, e.path) }
func (e *callPathError) Unwrap() error { return e.err }

// MarkDependencies includes f and its selected callees, including interface implementations.
func (c *Closure) MarkDependencies(f *types.Func, marked map[*types.Func]bool) {
	if marked[f] {
		return
	}
	marked[f] = true
	for callee := range c.callees[f] {
		c.MarkDependencies(callee, marked)
	}
}

// WithCallPath annotates a failure once, at the deepest failing function.
func (c *Closure) WithCallPath(f *types.Func, err error) error {
	var annotated *callPathError
	if c.parents[f.Origin()] == nil || errors.As(err, &annotated) {
		return err
	}
	var names []string
	for _, fn := range c.callPath(f) {
		names = append(names, frontend.FuncName(fn))
	}
	return &callPathError{err: err, path: strings.Join(names, " → ")}
}

// Read-only accessors for IR emission.
func (c *Closure) ContractTargets() []string                  { return c.contractTargets }
func (c *Closure) ContractID(f *types.Func) *ir.ContractID    { return c.contractIDs[f] }
func (c *Closure) Node(obj types.Object) ast.Node             { return c.nodes[obj] }
func (c *Closure) Context(obj types.Object) *frontend.Package { return c.contexts[obj] }
func (c *Closure) HasBody(obj types.Object) bool              { return c.bodies[obj] }
func (c *Closure) Target(inst types.Type) *types.Func         { return c.targets[inst] }
func (c *Closure) Table(obj types.Object) *ast.CompositeLit   { return c.tables[obj] }
func (c *Closure) Specs() []SpecSelection                     { return c.specs }
func (c *Closure) Worlds() WorldCache                         { return c.worlds.clone() }
func (c *Closure) Fields() FieldUses                          { return maps.Clone(c.fields) }
func (c *Closure) Methods() MethodUses                        { return c.methods }
func (c *Closure) Opaque() OpaqueErrors                       { return c.opaque }
func (c *Closure) UsesInterfaces() bool                       { return c.usesInterfaces }

type selector struct {
	instances    map[*types.Func][]specialization
	pkg          *frontend.Package
	sel          Closure
	initFuncs    []types.Object
	initializers map[types.Object]*types.Initializer
	effectful    map[*types.Initializer]bool
	all          map[types.Object]bool
	externs      map[string]*types.Func
	contracts    map[string]*types.Func
	expand       []func() (bool, error)
}

// Build computes the closure of every spec in suite, following each spec's
// dependencies before merging its declarations.
func Build(pkg *frontend.Package, suite *spec.Suite) (Closure, error) {
	return build(pkg, suite, nil, false, false)
}

// BuildFunc computes the closure of root alone. With goProofInputs, the
// receiver and parameters of root are marked as symbolic Go proof inputs.
func BuildFunc(pkg *frontend.Package, root *types.Func, goProofInputs bool) (Closure, error) {
	return build(pkg, nil, root, goProofInputs, false)
}

// BuildAfterInit selects a proof starting after successful initialization. The
// caller must report this premise. Only roots independent of global storage qualify.
func BuildAfterInit(pkg *frontend.Package, suite *spec.Suite, root *types.Func, goProofInputs bool) (Closure, error) {
	sel, err := build(pkg, suite, root, goProofInputs, true)
	if err != nil {
		return Closure{}, err
	}
	for _, d := range sel.Decls {
		if _, ok := d.(*types.Var); ok {
			return Closure{}, fmt.Errorf("proof depends on package variable %s", d.Name())
		}
	}
	return sel, nil
}

func build(pkg *frontend.Package, suite *spec.Suite, root *types.Func, goProofInputs, afterInit bool) (Closure, error) {
	if root != nil {
		suite = &spec.Suite{Specs: []spec.Case{{ID: frontend.FuncName(root)}}}
	}
	explicit, explicitNames, err := configuredWorld(pkg, suite)
	if err != nil {
		return Closure{}, err
	}
	s := newSelector(pkg, explicit)
	s.indexPackage()
	if afterInit {
		s.effectful = nil
		s.initFuncs = nil
	}
	if goProofInputs {
		s.sel.callees = make(map[*types.Func]map[*types.Func]bool)
		for _, p := range frontend.RecvAndParams(root) {
			if err := s.sel.fields.functionInput(p.Type(), map[types.Type]bool{}, true); err != nil {
				return Closure{}, err
			}
		}
	}

	for i := range suite.Specs {
		if err := s.selectSpec(&suite.Specs[i], explicitNames, root); err != nil {
			return Closure{}, err
		}
	}
	if err := s.expandAll(); err != nil {
		return Closure{}, err
	}
	return s.finalize(), nil
}

func newSelector(pkg *frontend.Package, explicit map[types.Type][]types.Type) *selector {
	return &selector{
		instances: map[*types.Func][]specialization{},
		pkg:       pkg,
		sel: Closure{
			parents:     map[*types.Func]*types.Func{},
			tables:      map[types.Object]*ast.CompositeLit{},
			targets:     map[types.Type]*types.Func{},
			contexts:    map[types.Object]*frontend.Package{},
			contractIDs: map[*types.Func]*ir.ContractID{},
			methods:     MethodUses{},
			worlds:      WorldCache{explicit: explicit, inferred: map[types.Type]inferredWorld{}},
			fields:      FieldUses{},
			bodies:      map[types.Object]bool{},
			nodes:       map[types.Object]ast.Node{},
		},
		initializers: map[types.Object]*types.Initializer{},
		effectful:    map[*types.Initializer]bool{},
		all:          map[types.Object]bool{},
		contracts:    map[string]*types.Func{},
	}
}

func (s *selector) expandAll() error {
	for {
		changed := false
		for _, step := range s.expand {
			added, err := step()
			if err != nil {
				return err
			}
			changed = changed || added
		}
		if !changed {
			return nil
		}
	}
}

func (s *selector) finalize() Closure {
	for obj := range s.all {
		s.sel.Decls = append(s.sel.Decls, obj)
	}
	slices.SortFunc(s.sel.Decls, func(a, b types.Object) int {
		return cmp.Or(cmp.Compare(a.Pos(), b.Pos()), cmp.Compare(a.Name(), b.Name()))
	})
	for _, init := range s.pkg.Info.InitOrder {
		if s.effectful[init] || slices.ContainsFunc(init.Lhs, func(v *types.Var) bool { return s.all[v] }) {
			s.sel.InitOrder = append(s.sel.InitOrder, init)
		}
	}
	for st, projection := range s.sel.fields {
		for i, used := range projection {
			if used >= 0 {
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
	return s.sel
}

func (s *selector) recordType(t types.Type) {
	if t != nil && types.IsInterface(t) {
		s.sel.usesInterfaces = true
	}
}

func (s *selector) indexPackage() {
	info := s.pkg.Info
	for _, f := range s.pkg.Files {
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				obj := info.Defs[d.Name]
				s.sel.nodes[obj] = d
				if d.Recv == nil && d.Name.Name == "init" {
					s.initFuncs = append(s.initFuncs, obj)
				}
			case *ast.GenDecl:
				// Implicitly repeated const specs inherit the previous value list.
				var constValues []ast.Expr
				for _, spec := range d.Specs {
					switch sp := spec.(type) {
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
							// Untyped vars get their RHS via InitOrder.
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
		if _, loaded := s.sel.nodes[init.Lhs[0]]; !loaded {
			continue
		}
		if !discardableInitializer(info, init.Rhs) {
			s.effectful[init] = true
		}
		for _, v := range init.Lhs {
			s.initializers[v] = init
		}
	}
}

func (s *selector) resolveOpaques(c *spec.Case) (map[types.Object]bool, error) {
	opaque := map[types.Object]bool{}
	for _, group := range []struct {
		names    []string
		field    string
		snapshot bool
	}{{c.Opaque, "opaque", false}, {c.OpaqueFunction, "opaque_function", true}} {
		for i, name := range group.names {
			f := resolveCall(s.pkg, name)
			where := fmt.Sprintf("spec %s %s[%d]", c.ID, group.field, i)
			if f == nil || f.Pkg() != s.pkg.Pkg || name != frontend.FuncName(f) || s.sel.nodes[f] == nil {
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
				if err := s.sel.fields.functionInput(arg.Type(), map[types.Type]bool{}, false); err != nil {
					return nil, fmt.Errorf("%s: %s parameter %s: %w", where, name, arg.Name(), err)
				}
			}
			if r := sig.Recv(); r != nil {
				if err := s.sel.fields.functionInput(r.Type(), map[types.Type]bool{}, false); err != nil {
					return nil, fmt.Errorf("%s: %s receiver: %w", where, name, err)
				}
			}
		}
	}
	return opaque, nil
}

type interfaceCall struct {
	selection *types.Selection
	caller    *types.Func
}

// specSelector tracks per-spec reachable declarations so a skip_init spec does not
// suppress package init functions for a later spec that touches the same global.
type specSelector struct {
	*selector
	current      *types.Func
	pkg          *frontend.Package
	spec         *spec.Case
	selected     SpecSelection
	opaque       map[types.Object]bool
	marked       map[*types.Func]bool
	seen         map[types.Object]bool
	calls        map[*ast.SelectorExpr]interfaceCall
	pendingTypes []types.Type
	byGlobal     map[types.Object][]types.Object
	err          error
}

func (s *selector) selectSpec(c *spec.Case, explicitNames []*types.TypeName, root *types.Func) error {
	selected, err := s.selectPredicates(c)
	if err != nil {
		return err
	}
	opaque, err := s.resolveOpaques(c)
	if err != nil {
		return err
	}

	ss := &specSelector{
		selector: s,
		pkg:      s.pkg,
		spec:     c,
		selected: selected,
		opaque:   opaque,
		marked:   map[*types.Func]bool{},
		seen:     map[types.Object]bool{},
		calls:    map[*ast.SelectorExpr]interfaceCall{},
	}

	// Variable initialization is a package entry point, even for a root with no globals.
	for _, init := range s.pkg.Info.InitOrder {
		if s.effectful[init] {
			ss.inspect(init.Rhs)
		}
	}
	if !c.SkipInit {
		for _, f := range s.initFuncs {
			if !onlyUpdatesGlobals(s.pkg.Info, s.sel.nodes[f].(*ast.FuncDecl).Body) {
				ss.visit(f)
			}
		}
	}
	if root != nil {
		ss.visit(root)
	}
	for _, name := range explicitNames {
		ss.visit(name)
	}
	decls, err := ss.selectDecls()
	if err != nil {
		return err
	}
	if err := ss.selectStepsAndPaths(decls); err != nil {
		return err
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

func (ss *specSelector) selectDecls() (map[string]types.Type, error) {
	c := ss.spec
	decls := make(map[string]types.Type, len(c.Decls))
	ss.selected.DeclTypes = make([]types.Type, len(c.Decls))
	labels := []string{"pre", "post"}
	for _, step := range c.Steps {
		if step.Snapshot != "" {
			labels = append(labels, step.Snapshot)
		}
	}
	for i, d := range c.Decls {
		t, names, err := ss.pkg.ResolveType(d.Type)
		if err != nil {
			return nil, fmt.Errorf("spec %s decls[%d]: %w", c.ID, i, err)
		}
		ss.recordType(t)
		decls[d.Name] = t
		ss.selected.DeclTypes[i] = t
		for _, label := range labels {
			if ss.selected.Symbols[label+"_"+d.Name] {
				ss.sel.fields.whole(t)
			}
		}
		for _, name := range names {
			ss.visit(name)
		}
	}
	return decls, nil
}

func (ss *specSelector) selectStepsAndPaths(decls map[string]types.Type) error {
	c := ss.spec
	resolve := func(path, field string) error {
		if _, ok := ss.selected.Paths[path]; ok {
			return nil
		}
		p, err := resolvePath(ss.pkg, decls, ss.sel.fields, path)
		if err != nil {
			return fmt.Errorf("spec %s %s: %w", c.ID, field, err)
		}
		ss.selected.Paths[path] = p
		return nil
	}
	for i, p := range c.Observe {
		if err := resolve(p, fmt.Sprintf("observe[%d]", i)); err != nil {
			return err
		}
	}
	ss.selected.StepCallees = make([]*types.Func, len(c.Steps))
	for i, step := range c.Steps {
		if step.SetField != "" {
			if err := resolve(step.SetField, fmt.Sprintf("steps[%d].set_field", i)); err != nil {
				return err
			}
		}
		if step.Call == "" {
			continue
		}
		f := resolveCall(ss.pkg, step.Call)
		if f == nil || ss.sel.nodes[f] == nil {
			return fmt.Errorf("spec %s steps[%d]: unknown function %q", c.ID, i, step.Call)
		}
		ss.selected.StepCallees[i] = f
		ss.sel.parents[f.Origin()] = nil
		sig := f.Type().(*types.Signature)
		ss.markContract(f)
		for j, name := range step.Returns {
			if j < sig.Results().Len() && ss.selected.Symbols["post_"+name] {
				ss.sel.fields.whole(sig.Results().At(j).Type())
			}
		}
		ss.visit(f)
	}
	return nil
}

func (ss *specSelector) markContract(f *types.Func) {
	if predicates := ss.selected.Contracts[f.Origin()]; len(predicates) > 0 && !ss.marked[f] {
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
	if node == nil || ss.err != nil {
		return
	}
	ast.Walk(syntaxVisitor(ss.visitLive), node)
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
		return ss.visitCall(n)
	case *ast.Ident:
		ss.visitIdent(n)
	case *ast.SelectorExpr:
		ss.visitSelector(n)
	}
	return syntaxVisitor(ss.visitLive)
}

func (ss *specSelector) visitCall(n *ast.CallExpr) ast.Visitor {
	info := ss.pkg.Info
	if frontend.BuiltinName(info, n.Fun) == "panic" && len(n.Args) == 1 {
		operands, err := PanicOperands(ss.pkg, n.Args[0])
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
	f, _ := frontend.CalleeFunc(info, n.Fun)
	ss.sel.opaque.observeCall(info, n, f)
	if f != nil && len(ss.spec.Contracts) > 0 {
		ss.markContract(f)
	}
	return syntaxVisitor(ss.visitLive)
}

func (ss *specSelector) visitIdent(n *ast.Ident) {
	info := ss.pkg.Info
	obj := info.Uses[n]
	if f, ok := obj.(*types.Func); ok && ss.sel.nodes[f] != nil && f.Type().(*types.Signature).TypeParams().Len() > 0 {
		if inst, ok := info.Instances[n]; ok {
			concrete, err := ss.specialize(n.Pos(), f, inst)
			if err != nil {
				ss.err = err
				return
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
}

func (ss *specSelector) visitSelector(n *ast.SelectorExpr) {
	sel := ss.pkg.Info.Selections[n]
	if sel == nil {
		return
	}
	if _, ok := sel.Recv().Underlying().(*types.Interface); ok && sel.Kind() == types.MethodVal {
		ss.calls[n] = interfaceCall{sel, ss.current}
		ss.sel.methods.selectMethod(sel, n)
	}
	path := sel.Index()
	if sel.Kind() != types.FieldVal {
		path = path[:len(path)-1]
	}
	ss.sel.fields.mark(sel.Recv(), path)
	ss.visit(sel.Obj())
}

func (ss *specSelector) visit(obj types.Object) {
	if ss.err != nil {
		return
	}
	if f, ok := obj.(*types.Func); ok {
		obj = f.Origin()
		if ss.sel.callees != nil && ss.current != nil && ss.sel.nodes[obj] != nil {
			if ss.sel.callees[ss.current] == nil {
				ss.sel.callees[ss.current] = make(map[*types.Func]bool)
			}
			ss.sel.callees[ss.current][f.Origin()] = true
		}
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
		f := obj.(*types.Func)
		if _, visited := ss.sel.parents[f]; !visited {
			ss.sel.parents[f] = ss.current
		}
		parent := ss.current
		ss.current = f
		defer func() {
			if ss.err != nil {
				ss.err = ss.sel.WithCallPath(f, ss.err)
			}
			ss.current = parent
		}()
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
	for _, call := range ss.calls {
		sel := call.selection
		world, _ := ss.sel.worlds.Lookup(sel.Recv())
		if open, _ := WorldPolicy(world); open {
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
			ss.current = call.caller
			ss.visit(f)
			ss.current = nil
		}
	}
	ss.mergeTypes()
	return len(ss.seen) > count, ss.err
}

// resolveCall finds the package function "F" or method "T.M" named by a spec step.
func resolveCall(pkg *frontend.Package, call string) *types.Func {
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
	if f := resolveCall(s.pkg, name); f != nil && s.pkg.CallName(f) == name {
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
				s.externs[s.pkg.CallName(fn)] = fn.Origin()
			}
		}
	}
	return s.externs[name]
}

func markContractFields(fields FieldUses, f *types.Func, names map[string]bool) {
	sig := f.Type().(*types.Signature)
	mark := func(v *types.Var, name string) {
		if names[name] {
			fields.whole(v.Type())
		}
	}
	for i, v := range frontend.RecvAndParams(f) {
		mark(v, fmt.Sprintf("arg%d", i))
	}
	for i := range sig.Results().Len() {
		mark(sig.Results().At(i), fmt.Sprintf("result%d", i))
	}
}

// Only omit an unused initializer if evaluating it is total and has no visible effects.
func discardableInitializer(info *types.Info, e ast.Expr) bool {
	if info.Types[e].Value != nil {
		return true
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident, *ast.FuncLit:
		return true
	case *ast.BinaryExpr:
		switch x.Op {
		case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
			return discardableInitializer(info, x.X) && discardableInitializer(info, x.Y)
		}
	case *ast.CompositeLit:
		if m, ok := info.TypeOf(x).Underlying().(*types.Map); ok && !frontend.IsScalar(m.Key()) {
			return false
		}
		for _, elt := range x.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				if !discardableInitializer(info, kv.Key) {
					return false
				}
				elt = kv.Value
			}
			if !discardableInitializer(info, elt) {
				return false
			}
		}
		return true
	}
	return false
}

// Such an init can matter only when one of its assigned globals is selected.
func onlyUpdatesGlobals(info *types.Info, body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	for _, stmt := range body.List {
		switch x := stmt.(type) {
		case *ast.IncDecStmt:
			if _, ok := ast.Unparen(x.X).(*ast.Ident); !ok {
				return false
			}
		case *ast.AssignStmt:
			if x.Tok != token.ASSIGN {
				return false
			}
			for _, lhs := range x.Lhs {
				if _, ok := ast.Unparen(lhs).(*ast.Ident); !ok {
					return false
				}
			}
			for _, rhs := range x.Rhs {
				if !discardableInitializer(info, rhs) {
					return false
				}
			}
		default:
			return false
		}
	}
	return true
}

// Index globals referenced by each init, following calls to package functions.
func initDependencies(pkg *frontend.Package, nodes map[types.Object]ast.Node, inits []types.Object, opaque map[types.Object]bool) map[types.Object][]types.Object {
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
