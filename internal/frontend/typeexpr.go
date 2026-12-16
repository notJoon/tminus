package frontend

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
)

// ResolveType checks a spec type expression and returns its type and referenced type names.
func (pkg *TypedPackage) ResolveType(text string) (types.Type, []*types.TypeName, error) {
	expr, err := parser.ParseExprFrom(pkg.Fset, "decl", text, 0)
	if err != nil {
		return nil, nil, err
	}
	pos, err := pkg.importScope(expr)
	if err != nil {
		return nil, nil, err
	}
	info := types.Info{Uses: make(map[*ast.Ident]types.Object), Types: make(map[ast.Expr]types.TypeAndValue)}
	// CheckExpr permits bare generic types at the top level. Require a usable element type.
	wrapped := &ast.ArrayType{Lbrack: expr.Pos(), Elt: expr}
	if err := types.CheckExpr(pkg.Fset, pkg.Pkg, pos, wrapped, &info); err != nil {
		return nil, nil, err
	}
	var names []*types.TypeName
	for _, obj := range info.Uses {
		if t, ok := obj.(*types.TypeName); ok {
			names = append(names, t)
		}
	}
	return info.Types[expr].Type, names, nil
}

func (pkg *TypedPackage) importScope(expr ast.Expr) (token.Pos, error) {
	// Imports live in file scopes. A spec has no file to disambiguate a reused qualifier.
	imports := map[string]*types.Package{}
	for node := range ast.Preorder(expr) {
		if sel, ok := node.(*ast.SelectorExpr); ok {
			if id, ok := sel.X.(*ast.Ident); ok {
				imports[id.Name] = nil
			}
		}
	}
	if len(imports) == 0 {
		return token.NoPos, nil
	}
	pos := token.NoPos
	for _, file := range pkg.Files {
		matched := 0
		for _, spec := range file.Imports {
			name := pkg.Info.PkgNameOf(spec)
			if name == nil || name.Name() == "_" {
				continue
			}
			prev, used := imports[name.Name()]
			if !used {
				continue
			}
			if prev != nil && prev != name.Imported() {
				return token.NoPos, fmt.Errorf("ambiguous import %q", name.Name())
			}
			imports[name.Name()] = name.Imported()
			matched++
		}
		if matched == len(imports) {
			pos = file.Pos()
		}
	}
	return pos, nil
}
