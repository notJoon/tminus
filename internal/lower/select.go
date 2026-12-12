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
	specs     []specSelection
	fields    fieldUses
	bodies    map[types.Object]bool
	Decls     []types.Object
	InitOrder []*types.Initializer
	nodes     map[types.Object]ast.Node
}

// Select follows each spec's dependencies before merging its declarations into the suite.
func Select(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (Selection, error) {
	result := Selection{
		fields: fieldUses{byType: map[*types.Struct][]int{}, byShape: map[string][]*types.Struct{}},
		bodies: map[types.Object]bool{},
		nodes:  make(map[types.Object]ast.Node),
	}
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
				for _, s := range d.Specs {
					switch s := s.(type) {
					case *ast.TypeSpec:
						result.nodes[pkg.Info.Defs[s.Name]] = s
					case *ast.ValueSpec:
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
		for _, name := range spec.Opaque {
			f := resolveCall(pkg, name)
			if f == nil {
				return Selection{}, fmt.Errorf("spec %s: unknown opaque function %q", spec.ID, name)
			}
			if canonical := localFuncName(f); name != canonical {
				return Selection{}, fmt.Errorf("spec %s: use declaring method %s in opaque", spec.ID, canonical)
			}
			opaque[f] = true
		}
		for name := range spec.Contracts {
			if externs == nil {
				externs = map[string]bool{}
				for _, obj := range pkg.Info.Uses {
					if f, ok := obj.(*types.Func); ok && f.Pkg() != pkg.Pkg {
						externs[f.FullName()] = true
					}
				}
			}
			if !knownContract(pkg, name, externs) {
				return Selection{}, fmt.Errorf("spec %s: unknown contract function %q", spec.ID, name)
			}
		}
		var byGlobal map[types.Object][]types.Object
		seen := make(map[types.Object]bool)
		var visit func(types.Object)
		var inspectErr error
		var inspect func(ast.Node)
		inspect = func(node ast.Node) {
			if node == nil || inspectErr != nil {
				return
			}
			ast.Inspect(node, func(n ast.Node) bool {
				if e, ok := n.(ast.Expr); ok {
					if tv := pkg.Info.Types[e]; tv.Value != nil {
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
						if constant.BoolVal(v) {
							inspect(n.Body)
						} else {
							inspect(n.Else)
						}
						return false
					}
				case *ast.CallExpr:
					if f, _ := calleeFunc(pkg.Info, n.Fun); f != nil && len(spec.Contracts) > 0 {
						name := f.FullName()
						if f.Pkg() == pkg.Pkg {
							name = localFuncName(f)
						}
						markContract(f, name)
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
			if decl, ok := node.(*ast.FuncDecl); ok {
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
		for obj := range seen {
			all[obj] = true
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
	result.fields.finish()
	return result, nil
}

func checkPanicArgument(pkg *frontend.TypedPackage, arg ast.Expr) error {
	var err error
	ast.Inspect(arg, func(n ast.Node) bool {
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
		obj, _, _ = types.LookupFieldOrMethod(types.NewPointer(t.Type()), false, pkg.Pkg, method)
	}
	if f, ok := obj.(*types.Func); ok {
		return f.Origin()
	}
	return nil
}

func knownContract(pkg *frontend.TypedPackage, name string, externs map[string]bool) bool {
	if f := resolveCall(pkg, name); f != nil && localFuncName(f) == name {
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
