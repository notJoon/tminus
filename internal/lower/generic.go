package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
)

type specialization struct {
	args *types.TypeList
	fn   *types.Func
}

// Recheck the body with concrete type names so local inference, operations and
// nested generic calls use the same type information as ordinary functions.
func (s *selector) specialize(f *types.Func, inst types.Instance) (*types.Func, error) {
	args := inst.TypeArgs
outer:
	for _, prev := range s.instances[f] {
		for i := range args.Len() {
			if !types.Identical(prev.args.At(i), args.At(i)) {
				continue outer
			}
		}
		return prev.fn, nil
	}
	decl := s.sel.nodes[f].(*ast.FuncDecl)
	if decl.Body == nil {
		return nil, fmt.Errorf("generic function %s has no body", f)
	}
	scopePkg := types.NewPackage(f.Pkg().Path(), f.Pkg().Name())
	scope := scopePkg.Scope()
	names := make([]string, args.Len())
	for i := range args.Len() {
		t := args.At(i)
		name := f.Type().(*types.Signature).TypeParams().At(i).Obj().Name()
		scope.Insert(types.NewTypeName(token.NoPos, scopePkg, name, t))
		names[i] = types.TypeString(t, types.RelativeTo(f.Pkg()))
	}
	for _, file := range s.pkg.Files {
		if file.Pos() <= f.Pos() && f.Pos() < file.End() {
			fileScope := s.pkg.Info.Scopes[file]
			for _, name := range fileScope.Names() {
				obj := fileScope.Lookup(name)
				if imp, ok := obj.(*types.PkgName); ok {
					obj = types.NewPkgName(imp.Pos(), scopePkg, name, imp.Imported())
				}
				scope.Insert(obj)
			}
			break
		}
	}
	for _, name := range f.Pkg().Scope().Names() {
		scope.Insert(f.Pkg().Scope().Lookup(name))
	}
	ctx := *s.pkg
	// The body is shared by every instantiation, so each needs its own Info.
	// Copying the package entries keeps package-level nodes resolvable from it.
	ctx.Info = frontend.NewTypeInfo()
	maps.Copy(ctx.Info.Types, s.pkg.Info.Types)
	maps.Copy(ctx.Info.Defs, s.pkg.Info.Defs)
	maps.Copy(ctx.Info.Uses, s.pkg.Info.Uses)
	maps.Copy(ctx.Info.Implicits, s.pkg.Info.Implicits)
	maps.Copy(ctx.Info.Selections, s.pkg.Info.Selections)
	maps.Copy(ctx.Info.Scopes, s.pkg.Info.Scopes)
	maps.Copy(ctx.Info.Instances, s.pkg.Info.Instances)
	sig := *decl.Type
	sig.TypeParams = nil
	lit := &ast.FuncLit{Type: &sig, Body: decl.Body}
	if err := types.CheckExpr(ctx.Fset, scopePkg, token.NoPos, lit, ctx.Info); err != nil {
		return nil, fmt.Errorf("instantiate %s: %w", f.Name(), err)
	}
	name := f.Name() + "[" + strings.Join(names, ",") + "]"
	concrete := types.NewFunc(f.Pos(), f.Pkg(), name, ctx.Info.TypeOf(lit).(*types.Signature))
	ctx.Info.Defs[decl.Name] = concrete
	copyDecl := *decl
	copyDecl.Type = &sig
	s.sel.nodes[concrete] = &copyDecl
	s.sel.contexts[concrete] = &ctx
	s.instances[f] = append(s.instances[f], specialization{args, concrete})
	return concrete, nil
}
