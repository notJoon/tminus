package lower

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
)

type specSelection struct {
	paths   map[string]resolvedPath
	symbols map[string]bool
}

// Selection lists source declarations and their required initializers in execution order.
type Selection struct {
	worlds         worldCache
	usesInterfaces bool
	basics         map[*types.Basic]bool
	specs          []specSelection
	fields         fieldUses
	bodies         map[types.Object]bool
	Decls          []types.Object
	InitOrder      []*types.Initializer
	nodes          map[types.Object]ast.Node
}

// Select follows each spec's dependencies before merging its declarations into the suite.
func Select(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (Selection, error) {
	result := Selection{
		basics: map[*types.Basic]bool{},
		fields: fieldUses{byType: map[*types.Struct][]int{}, byShape: map[string][]*types.Struct{}},
		bodies: map[types.Object]bool{},
		nodes:  make(map[types.Object]ast.Node),
	}
	recordType := func(t types.Type) {
		if t == nil {
			return
		}
		if types.IsInterface(t) {
			result.usesInterfaces = true
			return
		}
		if b, ok := types.Unalias(types.Default(t)).(*types.Basic); ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0 {
			result.basics[b] = true
		}
	}
	constExprs := map[types.Object]ast.Expr{}
	var initFuncs []types.Object
	for _, file := range pkg.Files {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				obj := pkg.Info.Defs[d.Name]
				result.nodes[obj] = d
				if d.Recv == nil && d.Name.Name == "init" {
					initFuncs = append(initFuncs, obj)
				}
			case *ast.GenDecl:
				var constValues []ast.Expr
				for _, s := range d.Specs {
					switch s := s.(type) {
					case *ast.TypeSpec:
						result.nodes[pkg.Info.Defs[s.Name]] = s
					case *ast.ValueSpec:
						if d.Tok == token.CONST {
							if len(s.Values) > 0 {
								constValues = s.Values
							}
							for i, name := range s.Names {
								constExprs[pkg.Info.Defs[name]] = constValues[i]
							}
						}
						if d.Tok == token.VAR {
							for _, name := range s.Names {
								result.nodes[pkg.Info.Defs[name]] = s.Type
							}
						}
					}
				}
			}
		}
	}
	initializers := make(map[types.Object]*types.Initializer)
	for _, init := range pkg.Info.InitOrder {
		for _, v := range init.Lhs {
			initializers[v] = init
		}
	}
	all := make(map[types.Object]bool)
	// Inspect the source of folded constants without selecting code or types for them.
	var checkFolded func(ast.Expr) error
	checkFolded = func(expr ast.Expr) error {
		var err error
		ast.Inspect(expr, func(n ast.Node) bool {
			if err != nil {
				return false
			}
			if id, ok := n.(*ast.Ident); ok {
				obj := pkg.Info.Uses[id]
				if rhs := constExprs[obj]; rhs != nil {
					delete(constExprs, obj)
					err = checkFolded(rhs)
					return false
				}
			}
			err = stringOperation(pkg, n)
			return err == nil
		})
		return err
	}
	explicit, explicitNames, err := configuredWorld(pkg, suite)
	if err != nil {
		return Selection{}, err
	}
	result.worlds = worldCache{explicit: explicit, inferred: map[string]inferredWorld{}}
	var expand []func() (bool, error)
	var externs map[string]bool
	// Track seen declarations per spec so a skip_init spec does not suppress
	// package init functions for a later spec that touches the same global.
	for _, spec := range suite.Specs {
		selected := specSelection{paths: map[string]resolvedPath{}, symbols: symbols(spec.Preconditions, spec.Postconditions)}
		result.specs = append(result.specs, selected)
		marked := map[*types.Func]bool{}
		markContract := func(f *types.Func, name string) {
			if predicates := spec.Contracts[name]; len(predicates) > 0 && !marked[f] {
				markContractFields(&result.fields, f, symbols(predicates))
				marked[f] = true
			}
		}
		opaque := map[types.Object]bool{}
		for _, group := range []struct {
			names    []string
			field    string
			snapshot bool
		}{{spec.Opaque, "opaque", false}, {spec.OpaqueFunction, "opaque_function", true}} {
			for i, name := range group.names {
				f := resolveCall(pkg, name)
				where := fmt.Sprintf("spec %s %s[%d]", spec.ID, group.field, i)
				if f == nil || f.Pkg() != pkg.Pkg || name != localFuncName(f) || result.nodes[f] == nil {
					return Selection{}, fmt.Errorf("%s: unknown opaque function %q", where, name)
				}
				if opaque[f] {
					return Selection{}, fmt.Errorf("%s: duplicate opaque target %q", where, name)
				}
				opaque[f] = true
				if !group.snapshot {
					continue
				}
				sig := f.Type().(*types.Signature)
				for arg := range sig.Params().Variables() {
					if err := result.fields.functionInput(arg.Type(), map[types.Type]bool{}); err != nil {
						return Selection{}, fmt.Errorf("%s: %s parameter %s: %w", where, name, arg.Name(), err)
					}
				}
				if r := sig.Recv(); r != nil {
					if err := result.fields.functionInput(r.Type(), map[types.Type]bool{}); err != nil {
						return Selection{}, fmt.Errorf("%s: %s receiver: %w", where, name, err)
					}
				}
			}
		}
		for name := range spec.Contracts {
			if externs == nil {
				externs = map[string]bool{}
				for _, obj := range pkg.Info.Uses {
					if f, ok := obj.(*types.Func); ok && f.Pkg() != pkg.Pkg {
						externs[callName(pkg, f)] = true
					}
				}
			}
			if !knownContract(pkg, name, externs) {
				return Selection{}, fmt.Errorf("spec %s: unknown contract function %q", spec.ID, name)
			}
		}
		var pendingTypes []types.Type
		mergeTypes := func() {
			result.worlds.candidates = append(result.worlds.candidates, pendingTypes...)
			pendingTypes = pendingTypes[:0]
		}
		var byGlobal map[types.Object][]types.Object
		seen := make(map[types.Object]bool)
		var visit func(types.Object)
		calls := map[*ast.SelectorExpr]*types.Selection{}
		var inspectErr error
		var inspect func(ast.Node)
		inspect = func(node ast.Node) {
			if node == nil || inspectErr != nil {
				return
			}
			ast.Inspect(node, func(n ast.Node) bool {
				if inspectErr != nil {
					return false
				}
				if err := stringOperation(pkg, n); err != nil {
					inspectErr = err
					return false
				}
				if e, ok := n.(ast.Expr); ok {
					recordType(pkg.Info.TypeOf(e))
					if tv := pkg.Info.Types[e]; tv.Value != nil {
						inspectErr = checkFolded(e)
						// Named and Alias types both expose their declaration.
						if t, ok := tv.Type.(interface{ Obj() *types.TypeName }); ok {
							visit(t.Obj())
						}
						return false
					}
				}
				switch n := n.(type) {
				case *ast.StructType:
					return false
				case *ast.IfStmt:
					if v := pkg.Info.Types[n.Cond].Value; v != nil {
						inspect(n.Init)
						if inspectErr == nil {
							inspectErr = checkFolded(n.Cond)
						}
						if constant.BoolVal(v) {
							inspect(n.Body)
						} else {
							inspect(n.Else)
						}
						return false
					}
				case *ast.CallExpr:
					if t, ok := types.Unalias(pkg.Info.TypeOf(n.Fun)).(*types.Named); ok && !pkg.Info.Types[n.Fun].IsType() {
						if _, ok := t.Underlying().(*types.Signature); ok {
							inspectErr = fmt.Errorf("%s: call through %s is unsupported: function values model equality only", pkg.Fset.PositionFor(n.Pos(), false), t)
							return false
						}
					}
					if f, _ := calleeFunc(pkg.Info, n.Fun); f != nil && len(spec.Contracts) > 0 {
						markContract(f, callName(pkg, f))
					}
					if builtinName(pkg.Info, n.Fun) == "panic" {
						if inspectErr == nil {
							inspectErr = checkPanicArgument(pkg, n.Args[0])
						}
						return false
					}
				case *ast.Ident:
					visit(pkg.Info.Uses[n])
				case *ast.SelectorExpr:
					if sel := pkg.Info.Selections[n]; sel != nil {
						if _, ok := sel.Recv().Underlying().(*types.Interface); ok && sel.Kind() == types.MethodVal {
							calls[n] = sel
						}
						path := sel.Index()
						if sel.Kind() != types.FieldVal {
							path = path[:len(path)-1]
						}
						result.fields.mark(sel.Recv(), path)
						visit(sel.Obj())
					}
				}
				return true
			})
		}
		visit = func(obj types.Object) {
			if f, ok := obj.(*types.Func); ok {
				obj = f.Origin()
			}
			node, ok := result.nodes[obj]
			if !ok || seen[obj] {
				return
			}
			seen[obj] = true
			if !all[obj] {
				all[obj] = true
				if n, ok := obj.(*types.TypeName); ok && !n.IsAlias() && !types.IsInterface(n.Type()) {
					pendingTypes = append(pendingTypes, n.Type())
				}
			}
			if decl, ok := node.(*ast.FuncDecl); ok {
				if decl.Type.TypeParams != nil {
					inspectErr = fmt.Errorf("%s: unsupported generic declaration %s", pkg.Fset.PositionFor(decl.Pos(), false), decl.Name)
					return
				}
				if opaque[obj] {
					inspect(decl.Type)
					if decl.Recv != nil {
						inspect(decl.Recv)
					}
					return
				}
				result.bodies[obj] = true
			}
			if _, typeDecl := node.(*ast.TypeSpec); !typeDecl {
				inspect(node)
			}
			if init := initializers[obj]; init != nil {
				for _, v := range init.Lhs {
					visit(v)
				}
				inspect(init.Rhs)
			}
			if _, ok := obj.(*types.Var); ok && !spec.SkipInit {
				if byGlobal == nil {
					byGlobal = initDependencies(pkg, result.nodes, initFuncs, opaque)
				}
				for _, f := range byGlobal[obj] {
					visit(f)
				}
			}
		}
		for _, name := range explicitNames {
			visit(name)
		}
		decls := map[string]types.Type{}
		labels := []string{"pre", "post"}
		for _, step := range spec.Steps {
			if step.Snapshot != "" {
				labels = append(labels, step.Snapshot)
			}
		}
		for i, d := range spec.Decls {
			t, names, err := declType(pkg, d.Type)
			if err != nil {
				return Selection{}, fmt.Errorf("spec %s decls[%d]: %w", spec.ID, i, err)
			}
			recordType(t)
			decls[d.Name] = t
			for _, label := range labels {
				if selected.symbols[label+"_"+d.Name] {
					result.fields.whole(t)
				}
			}
			for _, t := range names {
				visit(t)
			}
		}
		resolve := func(path, field string) error {
			if _, ok := selected.paths[path]; ok {
				return nil
			}
			p, err := resolvePath(pkg, decls, &result.fields, path)
			if err != nil {
				return fmt.Errorf("spec %s %s: %w", spec.ID, field, err)
			}
			selected.paths[path] = p
			return nil
		}
		for i, p := range spec.Observe {
			if err := resolve(p, fmt.Sprintf("observe[%d]", i)); err != nil {
				return Selection{}, err
			}
		}
		for i, step := range spec.Steps {
			if step.SetField != "" {
				if err := validateSupportedStep(spec.ID, i, &step); err != nil {
					return Selection{}, err
				}
				if err := resolve(step.SetField, fmt.Sprintf("steps[%d].set_field", i)); err != nil {
					return Selection{}, err
				}
			}
			if step.Call == "" {
				continue
			}
			// Visiting a method inspects its receiver, which selects the receiver type.
			f := resolveCall(pkg, step.Call)
			if f == nil || result.nodes[f] == nil {
				return Selection{}, fmt.Errorf("spec %s steps[%d]: unknown function %q", spec.ID, i, step.Call)
			}
			sig := f.Type().(*types.Signature)
			markContract(f, step.Call)
			for i, name := range step.Returns {
				if i < sig.Results().Len() && selected.symbols["post_"+name] {
					result.fields.whole(sig.Results().At(i).Type())
				}
			}
			visit(f)
		}
		if inspectErr != nil {
			return Selection{}, inspectErr
		}
		mergeTypes()
		if len(calls) > 0 {
			expand = append(expand, func() (bool, error) {
				count := len(seen)
				for _, sel := range calls {
					world := result.worlds.implementors(sel.Recv())
					if open, _ := worldPolicy(world); open {
						continue
					}
					for _, t := range world {
						method, indices, _ := types.LookupFieldOrMethod(t, false, sel.Obj().Pkg(), sel.Obj().Name())
						if method == nil {
							return false, fmt.Errorf("missing method %s on %s", sel.Obj().Name(), t)
						}
						result.fields.mark(t, indices[:len(indices)-1])
						f := method.(*types.Func)
						markContract(f, callName(pkg, f))
						visit(f)
					}
				}
				mergeTypes()
				return len(seen) > count, inspectErr
			})
		}
	}
	for {
		changed := false
		for _, visit := range expand {
			added, err := visit()
			changed = changed || added
			if err != nil {
				return Selection{}, err
			}
		}
		if !changed {
			break
		}
	}
	for obj := range all {
		result.Decls = append(result.Decls, obj)
	}
	slices.SortFunc(result.Decls, func(a, b types.Object) int { return cmp.Compare(a.Pos(), b.Pos()) })
	for _, init := range pkg.Info.InitOrder {
		if all[init.Lhs[0]] {
			result.InitOrder = append(result.InitOrder, init)
		}
	}
	for st, projection := range result.fields.byType {
		for i, v := range projection {
			if v >= 0 {
				recordType(st.Field(i).Type())
			}
		}
	}
	result.fields.finish()
	return result, nil
}

func stringOperation(pkg *frontend.TypedPackage, node ast.Node) error {
	var operand ast.Expr
	var op string
	switch n := node.(type) {
	case *ast.BinaryExpr:
		if n.Op != token.EQL && n.Op != token.NEQ {
			operand, op = n.X, n.Op.String()
		}
	case *ast.AssignStmt:
		if n.Tok == token.ADD_ASSIGN {
			operand, op = n.Lhs[0], "+="
		}
	case *ast.IndexExpr:
		operand, op = n.X, "index"
	case *ast.SliceExpr:
		operand, op = n.X, "slice"
	case *ast.RangeStmt:
		operand, op = n.X, "range"
	case *ast.CallExpr:
		switch builtinName(pkg.Info, n.Fun) {
		case "len":
			operand, op = n.Args[0], "len"
		case "copy":
			if len(n.Args) == 2 {
				operand, op = n.Args[1], "copy"
			}
		}
		if pkg.Info.Types[n.Fun].IsType() && len(n.Args) == 1 {
			src, dst := isString(pkg.Info.TypeOf(n.Args[0])), isString(pkg.Info.TypeOf(n))
			if src != dst && !types.IsInterface(pkg.Info.TypeOf(n)) {
				return fmt.Errorf("%s: unsupported string conversion: only equality is modeled", pkg.Fset.Position(n.Pos()))
			}
		}
	}
	if operand != nil && isString(pkg.Info.TypeOf(operand)) {
		return fmt.Errorf("%s: unsupported string %s: only equality is modeled", pkg.Fset.Position(node.Pos()), op)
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

func checkPanicArgument(pkg *frontend.TypedPackage, arg ast.Expr) error {
	var err error
	ast.Inspect(arg, func(n ast.Node) bool {
		if err == nil {
			err = stringOperation(pkg, n)
		}
		call, ok := n.(*ast.CallExpr)
		if !ok || err != nil {
			return err == nil
		}
		if pkg.Info.Types[call.Fun].IsType() || builtinName(pkg.Info, call.Fun) != "" {
			return true
		}
		fun := ast.Unparen(call.Fun)
		switch x := fun.(type) {
		case *ast.IndexExpr:
			fun = x.X
		case *ast.IndexListExpr:
			fun = x.X
		}
		f, _ := calleeFunc(pkg.Info, fun)
		switch {
		case f == nil:
			err = fmt.Errorf("%s: panic argument has an unresolved call target", pkg.Fset.Position(call.Pos()))
		case f.Pkg() == pkg.Pkg:
			err = fmt.Errorf("%s: panic argument calls target-package function %s", pkg.Fset.Position(call.Pos()), localFuncName(f))
		}
		return err == nil
	})
	return err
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

func knownContract(pkg *frontend.TypedPackage, name string, externs map[string]bool) bool {
	if f := resolveCall(pkg, name); f != nil && callName(pkg, f) == name {
		return true
	}
	// Imported functions and methods are keyed by go/types.Func.FullName.
	for _, imp := range pkg.Pkg.Imports() {
		if member, ok := strings.CutPrefix(name, imp.Path()+"."); ok {
			f, _ := imp.Scope().Lookup(member).(*types.Func)
			if f != nil && f.Exported() {
				return true
			}
		}
	}
	return externs[name]
}

// declType resolves a spec decl type in package scope and returns the type names it uses.
func declType(pkg *frontend.TypedPackage, text string) (types.Type, []*types.TypeName, error) {
	// CheckExpr is the type check used by Eval and also records referenced names.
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

func markContractFields(fields *fieldUses, f *types.Func, names map[string]bool) {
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
						ref := pkg.Info.Uses[id]
						if _, local := nodes[ref]; local {
							walk(ref)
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
