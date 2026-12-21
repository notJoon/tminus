package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/evalorder"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

type inputRef struct {
	path string
	ty   interface {
		types.Type
		Elem() types.Type
	}
	pos token.Position
}

type inputStorage struct {
	pointers, slices []inputRef
	privateInputs    map[string]string
}

// collect records the pointers and slices of an accepted input type before field projection
// discards possible aliases. It returns the input paths that hold unexported state.
func (s *inputStorage) collect(t types.Type, path string, pos token.Position, private bool) []string {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		s.slices = append(s.slices, inputRef{path, u, pos})
	case *types.Pointer:
		s.pointers = append(s.pointers, inputRef{path, u, pos})
		pointee := s.collect(u.Elem(), path, pos, false)
		if !private && !hasUnexportedField(u.Elem()) {
			return pointee
		}
		// The pointer's choices cover its pointee, so the pointer path alone reports them.
		return []string{path}
	case *types.Struct:
		var paths []string
		for f := range u.Fields() {
			if f.Name() != "_" {
				paths = append(paths, s.collect(f.Type(), path+"."+f.Name(), pos, private || !f.Exported())...)
			}
		}
		return paths
	}
	if private {
		return []string{path}
	}
	return nil
}

func (s *inputStorage) checkInputs(fset *token.FileSet, f *types.Func, mode FuncMode) error {
	name := frontend.FuncName(f)
	for _, p := range frontend.RecvAndParams(f) {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		pos := fset.PositionFor(p.Pos(), false)
		if reason := scanInput(p.Type(), true, ""); reason != "" {
			if mode == ModeScan {
				reason += "; write a VerifyXxx Go harness that constructs this value"
			}
			return fmt.Errorf("func %s: %s: unsupported symbolic input %s (%s): %s", name, pos, p.Name(), p.Type(), reason)
		}
		before := len(s.pointers)
		private := s.collect(p.Type(), p.Name(), pos, false)
		// Special case: only struct inputs with pointer fields, accepted with this check, track
		// unexported state. Inputs accepted before keep their unconditional verdicts.
		if _, ok := p.Type().Underlying().(*types.Struct); ok && len(s.pointers) > before {
			if s.privateInputs == nil {
				s.privateInputs = make(map[string]string)
			}
			for _, path := range private {
				s.privateInputs[path] = pos.String()
			}
		}
	}
	for i, ptr := range s.pointers {
		if i > 0 {
			prev := s.pointers[i-1]
			if !types.Identical(prev.ty.Elem(), ptr.ty.Elem()) {
				return fmt.Errorf("func %s: %s: symbolic pointer inputs %s and %s must point to the same scalar type (%s points to %s, %s points to %s)", name, ptr.pos, prev.path, ptr.path, prev.path, prev.ty.Elem(), ptr.path, ptr.ty.Elem())
			}
			if !frontend.IsScalar(ptr.ty.Elem()) {
				return fmt.Errorf("func %s: %s: symbolic pointer inputs %s and %s point to %s, which is not a scalar type", name, ptr.pos, prev.path, ptr.path, ptr.ty.Elem())
			}
		}
		for _, sp := range s.slices {
			if typeContainsElem(ptr.ty.Elem(), sp.ty.Elem()) {
				return fmt.Errorf("func %s: %s: symbolic pointer input %s (%s) may alias slice input %s ([]%s)", name, ptr.pos, ptr.path, ptr.ty, sp.path, sp.ty.Elem())
			}
		}
	}
	return nil
}

func typeContainsElem(t, elem types.Type) bool {
	if types.Identical(t.Underlying(), elem.Underlying()) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() != "_" && typeContainsElem(f.Type(), elem) {
				return true
			}
		}
	case *types.Array:
		return typeContainsElem(u.Elem(), elem)
	}
	return false
}

// Input pointers can select whole globals and pointer values held in globals. Input
// slices can select whole arrays and live slice backings. Reject other reachable
// storage overlaps before projection erases fields or Go type distinctions.
func (l *lowerer) checkGlobalInputOverlap() error {
	refs := slices.Concat(l.inputs.pointers, l.inputs.slices)
	for _, decl := range l.sel.Decls {
		g, ok := decl.(*types.Var)
		if !ok || g.Name() == "_" {
			continue
		}
		for _, ref := range refs {
			if unmodeledGlobalOverlap(g.Type(), ref) {
				return fmt.Errorf("func %s: %s: symbolic input %s (%s) may overlap unmodeled storage of package variable %s (%s)", frontend.FuncName(l.root), ref.pos, ref.path, ref.ty, g.Name(), g.Type())
			}
		}
	}
	return nil
}

func unmodeledGlobalOverlap(global types.Type, ref inputRef) bool {
	if ptr, ok := ref.ty.(*types.Pointer); ok {
		if types.Identical(ptr.Elem(), global) {
			return false
		}
		if stored, ok := global.Underlying().(*types.Pointer); ok && types.Identical(ptr.Elem(), stored.Elem()) {
			return false
		}
		return reachableOverlap(global, ptr.Elem())
	}
	// Scalar arrays and slices use the executor's typed backing candidates.
	switch u := global.Underlying().(type) {
	case *types.Basic:
		if frontend.IsScalar(global) {
			return false
		}
	case *types.Array:
		if frontend.IsScalar(u.Elem()) {
			return false
		}
	case *types.Slice:
		if frontend.IsScalar(u.Elem()) {
			return false
		}
	}
	return reachableOverlap(global, ref.ty.Elem())
}

func reachableOverlap(global, input types.Type) bool {
	seen := make(map[types.Type]bool)
	var visit func(types.Type) bool
	visit = func(t types.Type) bool {
		if seen[t] {
			return false
		}
		seen[t] = true
		if typeContainsElem(input, t) {
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return visit(u.Elem())
		case *types.Array:
			return visit(u.Elem())
		case *types.Slice:
			return visit(u.Elem())
		case *types.Struct:
			for field := range u.Fields() {
				if field.Name() != "_" && visit(field.Type()) {
					return true
				}
			}
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		default:
			return true // reference contents cannot be enumerated
		}
		return false
	}
	return visit(global)
}

// A scan can reuse initialized state only while no use can write or expose its storage.
func isMutableGlobal(pkg *frontend.Package, v *types.Var) bool {
	if v.Exported() {
		return true
	}
	sliceTy, slice := v.Type().Underlying().(*types.Slice)
	if slice {
		if !frontend.IsScalar(sliceTy.Elem()) {
			return true
		}
		// A read-only header can still refer to storage owned by another variable.
		for _, init := range pkg.Info.InitOrder {
			if slices.Contains(init.Lhs, v) {
				switch rhs := ast.Unparen(init.Rhs).(type) {
				case *ast.CompositeLit:
				case *ast.CallExpr:
					if frontend.BuiltinName(pkg.Info, rhs.Fun) != "make" {
						return true
					}
				default:
					return true
				}
			}
		}
	} else if !selfContained(v.Type()) {
		return true
	}
	for _, file := range pkg.Files {
		mutable := false
		ast.PreorderStack(file, nil, func(n ast.Node, parents []ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if ok && pkg.Info.Uses[id] == v {
				mutable = mutable || globalUseMayWrite(pkg.Info, id, parents, slice)
			}
			return !mutable
		})
		if mutable {
			return true
		}
	}
	return false
}

func selfContained(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Array:
		return selfContained(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if !selfContained(f.Type()) {
				return false
			}
		}
		return true
	default:
		return frontend.IsScalar(t)
	}
}

func globalUseMayWrite(info *types.Info, use ast.Node, parents []ast.Node, sharesBacking bool) bool {
	for i := len(parents) - 1; i >= 0; i-- {
		parent := parents[i]
		switch x := parent.(type) {
		case *ast.ParenExpr:
		case *ast.SelectorExpr:
			if addr, _ := frontend.RecvMode(info, x); addr {
				return true
			}
		case *ast.IndexExpr:
			if x.X != use {
				return sharesBacking
			}
			sharesBacking = false // indexing reads a scalar slice element
		case *ast.SliceExpr:
			return x.X == use || sharesBacking
		case *ast.UnaryExpr:
			return x.Op == token.AND || sharesBacking
		case *ast.AssignStmt:
			return sharesBacking || slices.ContainsFunc(x.Lhs, func(lhs ast.Expr) bool { return lhs == use })
		case *ast.IncDecStmt:
			return true
		case *ast.RangeStmt:
			return use == x.Key || use == x.Value || sharesBacking
		case *ast.CallExpr:
			name := frontend.BuiltinName(info, x.Fun)
			return sharesBacking && name != "len" && name != "cap"
		default:
			return sharesBacking
		}
		use = parent
	}
	return sharesBacking
}

func (l *lowerer) addScanHarness(f *types.Func, decl *ast.FuncDecl) error {
	name := frontend.FuncName(f)
	target := l.funcIDs[f]
	fn := &l.prog.Funcs[target]
	b := funcBuilder{irBuilder: l.newIRBuilder("$scan."+name, fn.Span), locals: make(map[*types.Var]ir.LocalID), order: evalorder.New(l.pkg, &l.types.worlds, decl.Body)}
	params := frontend.RecvAndParams(f)
	var premises []ast.Expr
	for _, stmt := range decl.Body.List {
		kind, arg, err := b.harnessStatement(stmt)
		if err != nil {
			return err
		}
		if kind != intrinsicAssume {
			break
		}
		var impure bool
		ast.Inspect(arg, func(n ast.Node) bool {
			switch e := n.(type) {
			case *ast.CallExpr:
				if !l.pkg.Info.Types[e.Fun].IsType() {
					impure = true
				}
			case *ast.UnaryExpr:
				if e.Op == token.AND || e.Op == token.ARROW {
					impure = true
				}
			}
			return !impure
		})
		if impure {
			return fmt.Errorf("%s: scan premise must read inputs without calls, address-taking or receives", l.pos(arg))
		}
		premises = append(premises, arg)
	}
	var args []ir.Operand
	for i, param := range fn.Params {
		local := fn.Locals[param]
		if local.Name == "" || local.Name == "_" {
			// The body cannot observe this argument, so its zero value suffices.
			args = append(args, b.load(decl, local.Type, b.tempLocal(local.Type)))
			continue
		}
		dst := b.allocValue(local.Type)
		b.emit(ir.Choose{Origin: b.origin(local.Span), Dst: dst, Input: local.Name})
		args = append(args, ir.Value{ID: dst})
		if len(premises) > 0 {
			id, err := b.addLocal(params[i], local.Span)
			if err != nil {
				return err
			}
			b.emit(ir.Assign{Origin: b.origin(local.Span), Dst: ir.Local{Local: id}, Src: ir.Value{ID: dst}})
		}
	}
	for _, arg := range premises {
		cond, err := b.evalExpr(arg)
		if err != nil {
			return err
		}
		b.emit(ir.Assume{Origin: b.at(arg), Cond: cond})
	}
	var dsts []ir.ValueID
	for _, ty := range fn.Results {
		dsts = append(dsts, b.allocValue(ty))
	}
	b.emit(ir.Call{Origin: b.origin(fn.Span), Callee: ir.Callee{Kind: ir.CalleeFunc, Func: target}, Args: args, Dsts: dsts})
	spec := harnessSpec(name, ir.FuncID(len(l.prog.Funcs)))
	spec.Replay = scanReplay(l.pkg.Pkg, f)
	spec.PrivateInputs = l.inputs.privateInputs
	if recv := f.Type().(*types.Signature).Recv(); recv != nil && recv.Name() != "" && recv.Name() != "_" {
		t := recv.Type()
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		spec.ReceiverHasUnexportedFields = hasUnexportedField(t)
	}
	l.prog.Specs = append(l.prog.Specs, spec)
	l.prog.Funcs = append(l.prog.Funcs, b.fn)
	return nil
}

// Follow value fields before projection can erase their source visibility.
func hasUnexportedField(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() != "_" && (!f.Exported() || hasUnexportedField(f.Type())) {
				return true
			}
		}
	case *types.Array:
		return hasUnexportedField(u.Elem())
	}
	return false
}

func scanInput(t types.Type, allowPointer bool, path string) string {
	var reason string
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			field := f.Name()
			if field == "_" {
				continue
			}
			if path != "" {
				field = path + "." + field
			}
			if reason := scanInput(f.Type(), allowPointer, field); reason != "" {
				return reason
			}
		}
		return ""
	case *types.Pointer:
		if allowPointer {
			return scanInput(u.Elem(), false, path)
		}
		reason = "second pointer level in symbolic input is unsupported"
	case *types.Array:
		if frontend.IsScalar(u.Elem()) {
			return ""
		}
		reason = "arrays of non-scalar elements are not inputs"
	case *types.Slice:
		if frontend.IsScalar(u.Elem()) {
			return ""
		}
		reason = "slices of non-scalar elements are not inputs"
	default:
		if frontend.IsScalar(t) {
			return ""
		}
		reason = "expected a scalar, scalar array or supported struct"
	}
	if path != "" {
		return fmt.Sprintf("field %s has unsupported type %s (%s)", path, t, reason)
	}
	return reason
}

// scanReplay spells the scanned call inside its own package, before aliases are resolved.
func scanReplay(pkg *types.Package, f *types.Func) *ir.ScanReplay {
	sig := f.Type().(*types.Signature)
	r := &ir.ScanReplay{
		Package:  pkg.Name(),
		Func:     f.Name(),
		Method:   sig.Recv() != nil,
		Variadic: sig.Variadic(),
		Params:   []ir.ReplayParam{},
	}
	if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
		r.Skip = "generic entry point"
	}
	for _, name := range pkg.Scope().Names() {
		if r.Skip != "" {
			break
		}
		if strings.HasPrefix(name, "tminus") || strings.HasPrefix(name, "Tminus") || slices.Contains([]string{"true", "new", "make", "int", "any"}, name) {
			r.Skip = fmt.Sprintf("package declares %s, which playback reserves", name)
		}
	}
	imports := make(map[*types.Package]string)
	qualifier := func(p *types.Package) string {
		if p == pkg {
			return ""
		}
		name, ok := imports[p]
		if !ok {
			name = fmt.Sprintf("tminusImport%d", len(imports))
			imports[p] = name
			r.Imports = append(r.Imports, ir.ReplayImport{Name: name, Path: importPath(p.Path())})
		}
		return name
	}
	for _, p := range frontend.RecvAndParams(f) {
		if r.Skip == "" {
			r.Skip = unspellable(pkg, p.Type())
		}
		r.Params = append(r.Params, ir.ReplayParam{Name: p.Name(), Type: types.TypeString(p.Type(), qualifier), Inaccessible: inaccessibleFields(pkg, p.Type())})
	}
	return r
}

func inaccessibleFields(pkg *types.Package, typ types.Type) []string {
	var paths []string
	seen := make(map[types.Type]bool)
	var walk func(types.Type, string)
	walk = func(t types.Type, path string) {
		if len(seen) >= 16 || seen[t] {
			return
		}
		seen[t] = true
		defer delete(seen, t)
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				next := path + "." + f.Name()
				if !f.Exported() && f.Pkg() != nil && f.Pkg() != pkg {
					paths = append(paths, next)
				} else {
					walk(f.Type(), next)
				}
			}
		case *types.Pointer:
			walk(u.Elem(), path+"*")
		case *types.Array:
			walk(u.Elem(), path+"[]")
		}
	}
	walk(typ, "")
	return paths
}

// importPath strips the vendor directory that source imports omit.
func importPath(path string) string {
	if i := strings.LastIndex(path, "/vendor/"); i >= 0 {
		return path[i+len("/vendor/"):]
	}
	return strings.TrimPrefix(path, "vendor/")
}

// unspellable names the first part of t that pkg cannot refer to.
func unspellable(pkg *types.Package, t types.Type) string {
	seen := make(map[types.Type]bool)
	var walk func(types.Type) string
	named := func(obj *types.TypeName, args *types.TypeList) string {
		if obj.Pkg() != nil && obj.Pkg() != pkg && !obj.Exported() {
			return fmt.Sprintf("type %s.%s is not visible from package %s", obj.Pkg().Name(), obj.Name(), pkg.Name())
		}
		for t := range args.Types() {
			if reason := walk(t); reason != "" {
				return reason
			}
		}
		return ""
	}
	walk = func(t types.Type) string {
		if seen[t] {
			return ""
		}
		seen[t] = true
		switch u := t.(type) {
		case *types.Named:
			return named(u.Obj(), u.TypeArgs())
		case *types.Alias:
			return named(u.Obj(), u.TypeArgs())
		case *types.Pointer:
			return walk(u.Elem())
		case *types.Slice:
			return walk(u.Elem())
		case *types.Array:
			return walk(u.Elem())
		case *types.Map:
			if reason := walk(u.Key()); reason != "" {
				return reason
			}
			return walk(u.Elem())
		case *types.Chan:
			return walk(u.Elem())
		case *types.Struct:
			for field := range u.Fields() {
				if !field.Exported() && field.Pkg() != pkg {
					return fmt.Sprintf("struct field %s of package %s is not visible from package %s", field.Name(), field.Pkg().Name(), pkg.Name())
				}
				if reason := walk(field.Type()); reason != "" {
					return reason
				}
			}
		case *types.Signature:
			for _, tuple := range []*types.Tuple{u.Params(), u.Results()} {
				for v := range tuple.Variables() {
					if reason := walk(v.Type()); reason != "" {
						return reason
					}
				}
			}
		}
		return ""
	}
	return walk(t)
}
