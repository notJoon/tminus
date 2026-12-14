package lower

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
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
}

// Selection lists source declarations and their required initializers in execution order.
type Selection struct {
	contractIDs     map[*types.Func]*ir.ContractID
	contractTargets []string
	methods         methodUses
	worlds          worldCache
	usesInterfaces  bool
	basics          map[*types.Basic]bool
	specs           []specSelection
	fields          fieldUses
	bodies          map[types.Object]bool
	Decls           []types.Object
	InitOrder       []*types.Initializer
	nodes           map[types.Object]ast.Node
}

type selector struct {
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
	explicit, explicitNames, err := configuredWorld(pkg, suite)
	if err != nil {
		return Selection{}, err
	}
	s := &selector{
		pkg: pkg,
		sel: Selection{
			contractIDs: map[*types.Func]*ir.ContractID{},
			methods:     methodUses{},
			worlds:      worldCache{explicit: explicit, inferred: map[types.Type]inferredWorld{}},
			basics:      map[*types.Basic]bool{},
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
		if err := s.selectSpec(&suite.Specs[i], explicitNames); err != nil {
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
	slices.SortFunc(s.sel.Decls, func(a, b types.Object) int { return cmp.Compare(a.Pos(), b.Pos()) })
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
	if t == nil {
		return
	}
	if types.IsInterface(t) {
		s.sel.usesInterfaces = true
		return
	}
	if b, ok := types.Unalias(types.Default(t)).(*types.Basic); ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0 {
		s.sel.basics[b] = true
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

func (s *selector) resolveSpecContracts(spec *frontend.VerificationSpec, selected *specSelection) error {
	for _, name := range slices.Sorted(maps.Keys(spec.Contracts)) {
		f := s.contracts[name]
		if f == nil {
			if s.externs == nil {
				s.externs = map[string]*types.Func{}
				for _, obj := range s.pkg.Info.Uses {
					if fn, ok := obj.(*types.Func); ok && fn.Pkg() != s.pkg.Pkg {
						s.externs[callName(s.pkg, fn)] = fn.Origin()
					}
				}
			}
			f = resolveContract(s.pkg, name, s.externs)
			if f == nil {
				return fmt.Errorf("spec %s: unknown contract function %q", spec.ID, name)
			}
			s.contracts[name] = f
		}
		predicates := make([]*frontend.Predicate, 0, len(spec.Contracts[name]))
		for _, text := range spec.Contracts[name] {
			p, err := spec.Predicate(text)
			if err != nil {
				return fmt.Errorf("spec %s: %w", spec.ID, err)
			}
			predicates = append(predicates, p)
		}
		selected.contracts[f] = predicates
	}
	return nil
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
			if f == nil || f.Pkg() != s.pkg.Pkg || name != localFuncName(f) || s.sel.nodes[f] == nil {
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

// Track seen declarations per spec so a skip_init spec does not suppress
// package init functions for a later spec that touches the same global.
func (s *selector) selectSpec(spec *frontend.VerificationSpec, explicitNames []*types.TypeName) error {
	selected, err := selectPredicates(spec)
	if err != nil {
		return err
	}
	if err := s.resolveSpecContracts(spec, &selected); err != nil {
		return err
	}
	opaque, err := s.resolveOpaques(spec)
	if err != nil {
		return err
	}

	marked := map[*types.Func]bool{}
	markContract := func(f *types.Func) {
		if predicates := selected.contracts[f.Origin()]; len(predicates) > 0 && !marked[f] {
			for _, p := range predicates {
				markContractFields(s.sel.fields, f, p.Symbols)
			}
			marked[f] = true
		}
	}

	var (
		pendingTypes []types.Type
		byGlobal     map[types.Object][]types.Object
		seen         = map[types.Object]bool{}
		calls        = map[*ast.SelectorExpr]*types.Selection{}
		inspectErr   error
		visit        func(types.Object)
		live, folded syntaxVisitor
	)
	mergeTypes := func() {
		s.sel.worlds.candidates = append(s.sel.worlds.candidates, pendingTypes...)
		pendingTypes = pendingTypes[:0]
	}
	inspect := func(node ast.Node) {
		if node != nil {
			ast.Walk(live, node)
		}
	}
	// Folded operands contribute operators and constant dependencies, but
	// their types and unevaluated calls do not enter the interface world.
	checkOps := func(n ast.Node) bool {
		if inspectErr == nil {
			inspectErr = checkNodeOps(s.pkg, n)
		}
		return inspectErr == nil
	}
	folded = func(n ast.Node) ast.Visitor {
		if !checkOps(n) {
			return nil
		}
		if id, ok := n.(*ast.Ident); ok {
			if c, ok := s.pkg.Info.Uses[id].(*types.Const); ok {
				visit(c)
			}
		}
		return folded
	}
	info := s.pkg.Info
	live = func(n ast.Node) ast.Visitor {
		if !checkOps(n) {
			return nil
		}
		if e, ok := n.(ast.Expr); ok {
			s.recordType(info.TypeOf(e))
			if tv := info.Types[e]; tv.Value != nil {
				if id, ok := e.(*ast.Ident); ok {
					visit(info.Uses[id])
				}
				if t, ok := tv.Type.(interface{ Obj() *types.TypeName }); ok {
					visit(t.Obj())
				}
				return folded
			}
		}
		switch n := n.(type) {
		case *ast.StructType:
			return nil
		case *ast.IfStmt:
			if v := info.Types[n.Cond].Value; v != nil {
				inspect(n.Init)
				ast.Walk(folded, n.Cond)
				if constant.BoolVal(v) {
					inspect(n.Body)
				} else {
					inspect(n.Else)
				}
				return nil
			}
		case *ast.CallExpr:
			if t, ok := types.Unalias(info.TypeOf(n.Fun)).(*types.Named); ok && !info.Types[n.Fun].IsType() {
				if _, ok := t.Underlying().(*types.Signature); ok {
					inspectErr = fmt.Errorf("%s: call through %s is unsupported: function values model equality only", s.pkg.Fset.PositionFor(n.Pos(), false), t)
					return nil
				}
			}
			if f, _ := calleeFunc(info, n.Fun); f != nil && len(spec.Contracts) > 0 {
				markContract(f)
			}
		case *ast.Ident:
			visit(info.Uses[n])
		case *ast.SelectorExpr:
			if sel := info.Selections[n]; sel != nil {
				if _, ok := sel.Recv().Underlying().(*types.Interface); ok && sel.Kind() == types.MethodVal {
					calls[n] = sel
					s.sel.methods.selectMethod(sel, n)
				}
				path := sel.Index()
				if sel.Kind() != types.FieldVal {
					path = path[:len(path)-1]
				}
				s.sel.fields.mark(sel.Recv(), path)
				visit(sel.Obj())
			}
		}
		return live
	}
	visit = func(obj types.Object) {
		if f, ok := obj.(*types.Func); ok {
			obj = f.Origin()
		}
		node, ok := s.sel.nodes[obj]
		if !ok || seen[obj] {
			return
		}
		seen[obj] = true
		if _, ok := obj.(*types.Const); ok {
			ast.Walk(folded, node)
			return
		}
		if !s.all[obj] {
			s.all[obj] = true
			if n, ok := obj.(*types.TypeName); ok && !n.IsAlias() && !types.IsInterface(n.Type()) {
				pendingTypes = append(pendingTypes, n.Type())
			}
		}
		if decl, ok := node.(*ast.FuncDecl); ok {
			if decl.Type.TypeParams != nil {
				inspectErr = fmt.Errorf("%s: unsupported generic declaration %s", s.pkg.Fset.PositionFor(decl.Pos(), false), decl.Name)
				return
			}
			if opaque[obj] {
				inspect(decl.Type)
				if decl.Recv != nil {
					inspect(decl.Recv)
				}
				return
			}
			s.sel.bodies[obj] = true
		}
		if _, typeDecl := node.(*ast.TypeSpec); !typeDecl {
			inspect(node)
		}
		if init := s.initializers[obj]; init != nil {
			for _, v := range init.Lhs {
				visit(v)
			}
			inspect(init.Rhs)
		}
		if _, ok := obj.(*types.Var); ok && !spec.SkipInit {
			if byGlobal == nil {
				byGlobal = initDependencies(s.pkg, s.sel.nodes, s.initFuncs, opaque)
			}
			for _, f := range byGlobal[obj] {
				visit(f)
			}
		}
	}

	for _, name := range explicitNames {
		visit(name)
	}
	decls := make(map[string]types.Type, len(spec.Decls))
	selected.declTypes = make([]types.Type, len(spec.Decls))
	labels := []string{"pre", "post"}
	for _, step := range spec.Steps {
		if step.Snapshot != "" {
			labels = append(labels, step.Snapshot)
		}
	}
	for i, d := range spec.Decls {
		t, names, err := declType(s.pkg, d.Type)
		if err != nil {
			return fmt.Errorf("spec %s decls[%d]: %w", spec.ID, i, err)
		}
		s.recordType(t)
		decls[d.Name] = t
		selected.declTypes[i] = t
		for _, label := range labels {
			if selected.symbols[label+"_"+d.Name] {
				s.sel.fields.whole(t)
			}
		}
		for _, name := range names {
			visit(name)
		}
	}

	resolve := func(path, field string) error {
		if _, ok := selected.paths[path]; ok {
			return nil
		}
		p, err := resolvePath(s.pkg, decls, s.sel.fields, path)
		if err != nil {
			return fmt.Errorf("spec %s %s: %w", spec.ID, field, err)
		}
		selected.paths[path] = p
		return nil
	}
	for i, p := range spec.Observe {
		if err := resolve(p, fmt.Sprintf("observe[%d]", i)); err != nil {
			return err
		}
	}
	selected.stepCallees = make([]*types.Func, len(spec.Steps))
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
		selected.stepCallees[i] = f
		sig := f.Type().(*types.Signature)
		markContract(f)
		for j, name := range step.Returns {
			if j < sig.Results().Len() && selected.symbols["post_"+name] {
				s.sel.fields.whole(sig.Results().At(j).Type())
			}
		}
		visit(f)
	}
	if inspectErr != nil {
		return inspectErr
	}
	s.sel.specs = append(s.sel.specs, selected)
	mergeTypes()
	if len(calls) > 0 {
		s.expand = append(s.expand, func() (bool, error) {
			count := len(seen)
			for _, sel := range calls {
				world, _ := s.sel.worlds.implementors(sel.Recv())
				if open, _ := worldPolicy(world); open {
					continue
				}
				for _, t := range world {
					method, indices, _ := types.LookupFieldOrMethod(t, false, sel.Obj().Pkg(), sel.Obj().Name())
					if method == nil {
						return false, fmt.Errorf("missing method %s on %s", sel.Obj().Name(), t)
					}
					s.sel.fields.mark(t, indices[:len(indices)-1])
					f := method.(*types.Func)
					markContract(f)
					visit(f)
				}
			}
			mergeTypes()
			return len(seen) > count, inspectErr
		})
	}
	return nil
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

func resolveContract(pkg *frontend.TypedPackage, name string, externs map[string]*types.Func) *types.Func {
	if f := resolveCall(pkg, name); f != nil && callName(pkg, f) == name {
		return f.Origin()
	}
	for _, imp := range pkg.Pkg.Imports() {
		if member, ok := strings.CutPrefix(name, imp.Path()+"."); ok {
			if f, _ := imp.Scope().Lookup(member).(*types.Func); f != nil && f.Exported() {
				return f.Origin()
			}
		}
	}
	return externs[name]
}

// declType resolves a spec decl type in package scope and returns the type names it uses.
func declType(pkg *frontend.TypedPackage, text string) (types.Type, []*types.TypeName, error) {
	expr, err := parser.ParseExprFrom(pkg.Fset, "decl", text, 0)
	if err != nil {
		return nil, nil, err
	}
	info := types.Info{Uses: make(map[*ast.Ident]types.Object), Types: make(map[ast.Expr]types.TypeAndValue)}
	if err := types.CheckExpr(pkg.Fset, pkg.Pkg, token.NoPos, expr, &info); err != nil {
		return nil, nil, err
	}
	tv := info.Types[expr]
	if !tv.IsType() {
		return nil, nil, fmt.Errorf("%q is not a type", text)
	}
	var names []*types.TypeName
	for _, obj := range info.Uses {
		if t, ok := obj.(*types.TypeName); ok {
			names = append(names, t)
		}
	}
	return tv.Type, names, nil
}

func callName(pkg *frontend.TypedPackage, f *types.Func) string {
	if f.Pkg() != nil && f.Pkg() != pkg.Pkg {
		return f.FullName()
	}
	return localFuncName(f)
}

func localFuncName(f *types.Func) string {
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
