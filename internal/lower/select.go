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

// Selection lists source declarations and their required initializers in execution order.
type Selection struct {
	Decls     []types.Object
	InitOrder []*types.Initializer
	nodes     map[types.Object]ast.Node
}

// Select follows each spec's dependencies before merging its declarations into the suite.
func Select(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (Selection, error) {
	result := Selection{nodes: make(map[types.Object]ast.Node)}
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
	// Track seen declarations per spec so a skip_init spec does not suppress
	// package init functions for a later spec that touches the same global.
	for _, spec := range suite.Specs {
		seen := make(map[types.Object]bool)
		var visit func(types.Object)
		var inspect func(ast.Node)
		inspect = func(node ast.Node) {
			if node == nil {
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
					if builtinName(pkg.Info, n.Fun) == "panic" {
						return false
					}
				case *ast.Ident:
					visit(pkg.Info.Uses[n])
				case *ast.SelectorExpr:
					if sel := pkg.Info.Selections[n]; sel != nil {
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
			inspect(node)
			if init := initializers[obj]; init != nil {
				for _, v := range init.Lhs {
					visit(v)
				}
				inspect(init.Rhs)
			}
			if _, ok := obj.(*types.Var); ok && !spec.SkipInit {
				for _, f := range initFuncs {
					visit(f)
				}
			}
		}
		for i, d := range spec.Decls {
			_, names, err := declType(pkg, d.Type)
			if err != nil {
				return Selection{}, fmt.Errorf("spec %s decls[%d]: %w", spec.ID, i, err)
			}
			for _, t := range names {
				visit(t)
			}
		}
		for i, step := range spec.Steps {
			if step.Call == "" {
				continue
			}
			// Visiting a method inspects its receiver, which selects the receiver type.
			f := resolveCall(pkg, step.Call)
			if f == nil || result.nodes[f] == nil {
				return Selection{}, fmt.Errorf("spec %s steps[%d]: unknown function %q", spec.ID, i, step.Call)
			}
			visit(f)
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
	return result, nil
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
