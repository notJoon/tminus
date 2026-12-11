package lower

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/token"
	"go/types"
	"math/big"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// Lower translates a type-checked Go package and suite spec into an unchecked CoreDraft.
func Lower(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (*CoreDraft, error) {
	if pkg == nil {
		return nil, errors.New("nil TypedPackage")
	}
	if suite == nil {
		return nil, errors.New("nil SuiteSpec")
	}
	if err := frontend.ValidateSuite(suite); err != nil {
		return nil, err
	}
	selection, err := Select(pkg, suite)
	if err != nil {
		return nil, err
	}

	return LowerSelected(pkg, suite, selection)
}

// LowerSelected translates the declarations selected for a validated suite.
func LowerSelected(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec, selection Selection) (*CoreDraft, error) {
	l := &lowerer{
		pkg:     pkg,
		fileIDs: make(map[*token.File]ir.FileID, len(pkg.Files)),
		funcIDs: make(map[*types.Func]ir.FuncID),
		structs: make(map[*types.Struct]ir.TypeID),
		named:   make(map[*types.TypeName]ir.TypeID),
		typeIDs: make(map[ir.Type]ir.TypeID),
	}
	l.prog.Version = ir.Version
	l.prog.Funcs = append(l.prog.Funcs, ir.Func{Name: "global_init"})

	for _, af := range pkg.Files {
		tf := pkg.Fset.File(af.Pos())
		if tf == nil {
			return nil, errors.New("AST file missing from token.FileSet")
		}
		fid := ir.FileID(len(l.prog.Files))
		l.prog.Files = append(l.prog.Files, ir.File{Path: tf.Name()})
		l.fileIDs[tf] = fid
	}

	for _, obj := range selection.Decls {
		if f, ok := obj.(*types.Func); ok {
			l.funcIDs[f] = ir.FuncID(len(l.funcIDs) + 1)
		}
	}
	l.edges = make(map[ir.FuncID][]callEdge)
	for _, obj := range selection.Decls {
		switch d := obj.(type) {
		case *types.Func:
			if err := l.lowerFuncDecl(selection.nodes[obj].(*ast.FuncDecl)); err != nil {
				return nil, err
			}
		case *types.TypeName:
			if _, err := l.lowerType(d.Type()); err != nil {
				return nil, fmt.Errorf("%s: type %s: %w", l.posOf(d.Pos()), d.Name(), err)
			}
		case *types.Var:
			return nil, fmt.Errorf("%s: package variable %s is not supported yet", l.posOf(d.Pos()), d.Name())
		}
	}

	if err := l.checkRecursion(); err != nil {
		return nil, err
	}
	for i := range suite.Specs {
		if err := l.lowerSpec(&suite.Specs[i], suite.SMTDefs); err != nil {
			return nil, err
		}
	}

	return &CoreDraft{Program: l.prog}, nil
}

type lowerer struct {
	edges   map[ir.FuncID][]callEdge
	pkg     *frontend.TypedPackage
	prog    ir.Program
	fileIDs map[*token.File]ir.FileID
	funcIDs map[*types.Func]ir.FuncID
	named   map[*types.TypeName]ir.TypeID
	structs map[*types.Struct]ir.TypeID
	// Structural keys contain only scalar fields.
	typeIDs map[ir.Type]ir.TypeID
}

func (l *lowerer) pos(n ast.Node) token.Position {
	return l.posOf(n.Pos())
}

// posOf ignores //line directives so positions match the files on disk.
func (l *lowerer) posOf(p token.Pos) token.Position {
	return l.pkg.Fset.PositionFor(p, false)
}

func (l *lowerer) intern(t ir.Type) ir.TypeID {
	if id, ok := l.typeIDs[t]; ok {
		return id
	}
	id := ir.TypeID(len(l.prog.Types))
	l.prog.Types = append(l.prog.Types, t)
	l.typeIDs[t] = id
	return id
}

func (l *lowerer) baseType(id ir.TypeID) ir.Type {
	return l.prog.Types[l.prog.Underlying(id)]
}

func (l *lowerer) lowerType(t types.Type) (ir.TypeID, error) {
	switch t := types.Unalias(types.Default(t)).(type) {
	case *types.Named:
		if id, ok := l.named[t.Obj()]; ok {
			return id, nil
		}
		switch t.Underlying().(type) {
		case *types.Array, *types.Struct, *types.Basic:
		default:
			return 0, fmt.Errorf("unsupported named type %s", t)
		}
		base, err := l.lowerType(t.Underlying())
		if err != nil {
			return 0, err
		}
		id := ir.TypeID(len(l.prog.Types))
		l.prog.Types = append(l.prog.Types, ir.NamedType{Name: t.Obj().Name(), Underlying: base})
		l.named[t.Obj()] = id
		return id, nil
	case *types.Struct:
		for other, id := range l.structs {
			if types.Identical(other, t) {
				return id, nil
			}
		}
		fields := make([]ir.Field, t.NumFields())
		for i := range t.NumFields() {
			f := t.Field(i)
			if _, ok := types.Unalias(f.Type()).(*types.Basic); !ok {
				return 0, fmt.Errorf("unsupported struct field %s", f)
			}
			id, err := l.lowerType(f.Type())
			if err != nil {
				return 0, err
			}
			fields[i] = ir.Field{Name: f.Name(), Type: id}
		}
		id := ir.TypeID(len(l.prog.Types))
		l.prog.Types = append(l.prog.Types, ir.StructType{Fields: fields})
		l.structs[t] = id
		return id, nil
	case *types.Array:
		if _, ok := types.Unalias(t.Elem()).(*types.Basic); !ok {
			return 0, fmt.Errorf("unsupported array element type %s", t.Elem())
		}
		elem, err := l.lowerType(t.Elem())
		if err != nil {
			return 0, err
		}
		return l.intern(ir.ArrayType{Len: t.Len(), Elem: elem}), nil
	case *types.Pointer:
		elem, err := l.lowerType(t.Elem())
		if err != nil {
			return 0, err
		}
		return l.intern(ir.PointerType{Elem: elem}), nil
	case *types.Basic:
		if t.Kind() == types.Bool {
			return l.intern(ir.BoolType{}), nil
		}
		if t.Info()&types.IsInteger != 0 {
			bits := int(types.SizesFor("gc", "amd64").Sizeof(t)) * 8
			return l.intern(ir.IntType{Bits: bits, Signed: t.Info()&types.IsUnsigned == 0}), nil
		}
	}
	return 0, fmt.Errorf("unsupported Go type %s", t)
}

func (l *lowerer) lowerDeclType(specID string, idx int, d *frontend.DeclSpec) (ir.TypeID, error) {
	if d.MaxCap != 0 {
		return 0, fmt.Errorf("spec %s decls[%d]: max_cap is not supported yet", specID, idx)
	}
	if d.LenSym != "" {
		return 0, fmt.Errorf("spec %s decls[%d]: len_sym is not supported yet", specID, idx)
	}
	t, _, err := declType(l.pkg, d.Type)
	if err != nil {
		return 0, fmt.Errorf("spec %s decls[%d]: %w", specID, idx, err)
	}
	id, err := l.lowerType(t)
	if err != nil {
		return 0, fmt.Errorf("spec %s decls[%d]: %w", specID, idx, err)
	}
	return id, nil
}

func (l *lowerer) spanOf(n ast.Node) *ir.Span {
	pos, end := n.Pos(), n.End()
	tf := l.pkg.Fset.File(pos)
	if tf == nil {
		return nil
	}
	fid, ok := l.fileIDs[tf]
	if !ok {
		return nil
	}
	start := tf.PositionFor(pos, false)
	return &ir.Span{
		Line:  start.Line,
		Col:   start.Column,
		File:  fid,
		Start: tf.Offset(pos),
		End:   tf.Offset(end),
	}
}

func (l *lowerer) hashFuncDecl(decl *ast.FuncDecl) (string, error) {
	var buf bytes.Buffer
	if err := format.Node(&buf, l.pkg.Fset, decl); err != nil {
		return "", fmt.Errorf("format func %s: %w", decl.Name.Name, err)
	}
	sum := sha256.Sum256(buf.Bytes())
	return hex.EncodeToString(sum[:]), nil
}

func (l *lowerer) lowerFuncDecl(decl *ast.FuncDecl) error {
	name := decl.Name.Name
	if name == "init" {
		return fmt.Errorf("%s: package init functions are not supported yet", l.pos(decl))
	}
	if decl.Body == nil {
		return fmt.Errorf("%s: func %s: bodyless functions are not supported", l.pos(decl), name)
	}

	obj, ok := l.pkg.Info.Defs[decl.Name].(*types.Func)
	if !ok {
		return fmt.Errorf("%s: func %s: missing type info", l.pos(decl), name)
	}
	sig := obj.Type().(*types.Signature)
	if sig.TypeParams().Len() > 0 {
		return fmt.Errorf("%s: func %s: type parameters are not supported", l.pos(decl), name)
	}
	if sig.Variadic() {
		return fmt.Errorf("%s: func %s: variadic parameters are not supported", l.pos(decl), name)
	}

	fb := l.newFuncBuilder(name, l.spanOf(decl))
	fb.markAddresses(decl.Body)

	fields := decl.Type.Params.List
	if recv := sig.Recv(); recv != nil {
		base := recv.Type()
		ptr, isPtr := base.(*types.Pointer)
		if isPtr {
			base = ptr.Elem()
		}
		id, err := l.lowerType(base)
		if err != nil {
			return fmt.Errorf("%s: %w", l.pos(decl.Recv), err)
		}
		named, ok := l.prog.Types[id].(ir.NamedType)
		if !ok {
			return fmt.Errorf("%s: expected named receiver", l.pos(decl.Recv))
		}
		named.Methods = append(named.Methods, ir.FuncID(len(l.prog.Funcs)))
		l.prog.Types[id] = named
		fb.fn.Recv = &ir.Receiver{Type: id, Ptr: isPtr}
		name = named.Name + "." + name
		fb.fn.Name = name
		fields = append(slices.Clone(decl.Recv.List), fields...)
	}
	for _, field := range fields {
		if len(field.Names) == 0 {
			ty, err := l.lowerType(l.pkg.Info.TypeOf(field.Type))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(field), err)
			}
			fb.fn.Params = append(fb.fn.Params, fb.addSpecLocal("", ty))
			continue
		}
		for _, ident := range field.Names {
			v, ok := l.pkg.Info.Defs[ident].(*types.Var)
			if !ok {
				return fmt.Errorf("%s: func %s: missing parameter symbol %s", l.pos(ident), name, ident.Name)
			}
			locID, err := fb.addLocal(v, l.spanOf(ident))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(ident), err)
			}
			fb.fn.Params = append(fb.fn.Params, locID)
		}
	}

	for i := range sig.Results().Len() {
		r := sig.Results().At(i)
		if r.Name() != "" {
			loc, err := fb.addLocal(r, l.spanOf(decl.Type.Results))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(decl), err)
			}
			fb.results = append(fb.results, loc)
		}
		tyID, err := l.lowerType(r.Type())
		if err != nil {
			return fmt.Errorf("%s: func %s result %d: %w", l.pos(decl), name, i, err)
		}
		fb.fn.Results = append(fb.fn.Results, tyID)
	}

	hash, err := l.hashFuncDecl(decl)
	if err != nil {
		return err
	}
	fb.fn.Hash = hash

	for _, stmt := range decl.Body.List {
		if err := fb.lowerStmt(stmt); err != nil {
			return fmt.Errorf("func %s: %w", name, err)
		}
	}

	l.prog.Funcs = append(l.prog.Funcs, fb.fn)
	return nil
}

type funcBuilder struct {
	effectCache map[ast.Expr]exprEffects
	addressed   map[types.Object]bool
	results     []ir.LocalID
	l           *lowerer
	fn          ir.Func
	locals      map[*types.Var]ir.LocalID
	labels      map[string]ir.LabelID
	nextStmt    ir.StmtID
}

// newFuncBuilder starts slices empty rather than nil so they serialize as []
// and the golden JSON stays stable.
func (l *lowerer) newFuncBuilder(name string, span *ir.Span) *funcBuilder {
	return &funcBuilder{
		l:      l,
		locals: make(map[*types.Var]ir.LocalID),
		labels: make(map[string]ir.LabelID),
		fn: ir.Func{
			Name:    name,
			Params:  []ir.LocalID{},
			Results: []ir.TypeID{},
			Locals:  []ir.LocalDecl{},
			Values:  []ir.TypeID{},
			Body:    ir.Block{},
			Span:    span,
		},
	}
}

func (fb *funcBuilder) origin(span *ir.Span) ir.Origin {
	id := fb.nextStmt
	fb.nextStmt++
	return ir.Origin{Stmt: id, Span: span}
}

// specOrigin points a harness statement at the spec field it came from, since
// harness code has no Go source span.
func (fb *funcBuilder) specOrigin(specID, field string) ir.Origin {
	o := fb.origin(nil)
	o.Spec = &ir.SpecPath{Spec: specID, Field: field}
	return o
}

// lowerConds lowers raw spec conditions to Raw followed by the statement wrap builds.
func (fb *funcBuilder) lowerConds(specID, kind string, conds []string, binds []ir.Bind, wrap func(ir.Origin, ir.Operand) ir.Stmt) {
	boolTy := fb.l.intern(ir.BoolType{})
	for j, text := range conds {
		field := fmt.Sprintf("%s[%d]", kind, j)
		dst := fb.allocValue(boolTy)
		raw := ir.Raw{Origin: fb.specOrigin(specID, field), Dst: dst, Text: text, Binds: binds}
		fb.fn.Body = append(fb.fn.Body, raw, wrap(fb.specOrigin(specID, field), ir.Value{ID: dst}))
	}
}

// emitEval appends an Eval of op over args and returns its result value.
func (fb *funcBuilder) emitEval(n ast.Node, op ir.Op, ty ir.TypeID, args ...ir.Operand) ir.Operand {
	dst := fb.allocValue(ty)
	fb.fn.Body = append(fb.fn.Body, ir.Eval{
		Origin: fb.origin(fb.l.spanOf(n)),
		Dst:    dst,
		Op:     op,
		Args:   args,
		Type:   ty,
	})
	return ir.Value{ID: dst}
}

func (fb *funcBuilder) addLocal(v *types.Var, span *ir.Span) (ir.LocalID, error) {
	tyID, err := fb.l.lowerType(v.Type())
	if err != nil {
		return 0, err
	}
	id := ir.LocalID(len(fb.fn.Locals))
	fb.fn.Locals = append(fb.fn.Locals, ir.LocalDecl{
		Name: v.Name(),
		Type: tyID,
		Span: span,
	})
	fb.locals[v] = id
	return id, nil
}

func (fb *funcBuilder) addSpecLocal(name string, tyID ir.TypeID) ir.LocalID {
	id := ir.LocalID(len(fb.fn.Locals))
	fb.fn.Locals = append(fb.fn.Locals, ir.LocalDecl{
		Name: name,
		Type: tyID,
	})
	return id
}

func (fb *funcBuilder) allocValue(ty ir.TypeID) ir.ValueID {
	id := ir.ValueID(len(fb.fn.Values))
	fb.fn.Values = append(fb.fn.Values, ty)
	return id
}

func (fb *funcBuilder) lowerStmt(stmt ast.Stmt) error {
	switch s := stmt.(type) {
	case nil, *ast.EmptyStmt:
		return nil
	case *ast.IfStmt:
		if err := fb.lowerStmt(s.Init); err != nil {
			return err
		}
		cond, err := fb.evalExpr(s.Cond)
		if err != nil {
			return err
		}
		then, err := fb.capture(func() error { return fb.lowerStmt(s.Body) })
		if err != nil {
			return err
		}
		els, err := fb.capture(func() error { return fb.lowerStmt(s.Else) })
		if err != nil {
			return err
		}
		fb.emitIf(s, cond, then, els)
		return nil
	case *ast.ExprStmt:
		if call, ok := s.X.(*ast.CallExpr); ok {
			_, err := fb.call(call)
			return err
		}
		return fmt.Errorf("%s: unsupported expression statement", fb.l.pos(s))
	case *ast.SwitchStmt:
		return fb.lowerSwitch(s)
	case *ast.LabeledStmt:
		fb.fn.Body = append(fb.fn.Body, ir.Label{Origin: fb.origin(fb.l.spanOf(s.Label)), Target: fb.label(s.Label)})
		return fb.lowerStmt(s.Stmt)
	case *ast.BranchStmt:
		if s.Tok != token.GOTO {
			return fmt.Errorf("%s: unsupported %s statement", fb.l.pos(s), s.Tok)
		}
		if fb.l.pkg.Info.Uses[s.Label].Pos() <= s.Pos() {
			return fmt.Errorf("%s: backward goto %s", fb.l.pos(s), s.Label)
		}
		fb.fn.Body = append(fb.fn.Body, ir.Jump{Origin: fb.origin(fb.l.spanOf(s)), Target: fb.label(s.Label)})
		return nil
	case *ast.DeclStmt:
		decl, ok := s.Decl.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR {
			return fmt.Errorf("%s: unsupported local declaration", fb.l.pos(s))
		}
		for _, sp := range decl.Specs {
			v := sp.(*ast.ValueSpec)
			if len(v.Values) > 0 {
				lhs := make([]ast.Expr, len(v.Names))
				for i, n := range v.Names {
					lhs[i] = n
				}
				if err := fb.lowerStmt(&ast.AssignStmt{Lhs: lhs, Tok: token.DEFINE, Rhs: v.Values}); err != nil {
					return err
				}
			} else {
				for _, n := range v.Names {
					if n.Name != "_" {
						if _, err := fb.addLocal(fb.l.pkg.Info.Defs[n].(*types.Var), fb.l.spanOf(n)); err != nil {
							return fmt.Errorf("%s: %w", fb.l.pos(n), err)
						}
					}
				}
			}
		}
		return nil
	case *ast.IncDecStmt:
		op := ir.OpAdd
		if s.Tok == token.DEC {
			op = ir.OpSub
		}
		return fb.update(s, s.X, op, nil)
	case *ast.BlockStmt:
		for _, inner := range s.List {
			if err := fb.lowerStmt(inner); err != nil {
				return err
			}
		}
		return nil

	case *ast.AssignStmt:
		if s.Tok != token.DEFINE && s.Tok != token.ASSIGN {
			// go/token lists x op= y tokens in the same order as the binary operators.
			op, err := lowerBinaryOp(s.Tok - token.ADD_ASSIGN + token.ADD)
			if err != nil {
				return fmt.Errorf("%s: unsupported assignment operator %s", fb.l.pos(s), s.Tok)
			}
			return fb.update(s, s.Lhs[0], op, s.Rhs[0])
		}
		if err := fb.assignmentOrder(s); err != nil {
			return err
		}
		// Capture destination addresses before evaluating the right side.
		places := make([]ir.Place, len(s.Lhs))
		for i, lhs := range s.Lhs {
			if _, ok := ast.Unparen(lhs).(*ast.Ident); ok {
				continue
			}
			p, err := fb.place(lhs)
			if err != nil {
				return err
			}
			places[i] = p
		}
		rhsOps, err := fb.exprList(s.Rhs)
		if err != nil {
			return err
		}
		if len(rhsOps) != len(s.Lhs) {
			return fmt.Errorf("%s: assignment arity", fb.l.pos(s))
		}

		stmtSpan := fb.l.spanOf(s)
		for i, lhs := range s.Lhs {
			if p := places[i]; p != nil {
				fb.placeTraps(lhs, p)
				fb.fn.Body = append(fb.fn.Body, ir.Assign{Origin: fb.origin(stmtSpan), Dst: p, Src: rhsOps[i]})
				continue
			}
			ident := ast.Unparen(lhs).(*ast.Ident)
			if ident.Name == "_" {
				continue
			}

			// Defs holds a Var only for names this := newly declares. Redeclared
			// names and plain = targets resolve through Uses.
			var locID ir.LocalID
			var err error
			if v, ok := fb.l.pkg.Info.Defs[ident].(*types.Var); ok {
				locID, err = fb.addLocal(v, fb.l.spanOf(ident))
			} else {
				locID, err = fb.lookupLocal(ident)
			}
			if err != nil {
				return err
			}

			fb.fn.Body = append(fb.fn.Body, ir.Assign{
				Origin: fb.origin(stmtSpan),
				Dst:    ir.Local{Local: locID},
				Src:    rhsOps[i],
			})
		}
		return nil

	case *ast.ReturnStmt:
		vals, err := fb.exprList(s.Results)
		if err != nil {
			return err
		}
		if len(s.Results) == 0 {
			for _, loc := range fb.results {
				vals = append(vals, fb.load(s, fb.fn.Locals[loc].Type, ir.Local{Local: loc}))
			}
		}
		fb.fn.Body = append(fb.fn.Body, ir.Return{
			Origin: fb.origin(fb.l.spanOf(s)),
			Vals:   vals,
		})
		return nil

	default:
		return fmt.Errorf("%s: unsupported Go statement %T", fb.l.pos(stmt), stmt)
	}
}

func (fb *funcBuilder) lookupLocal(ident *ast.Ident) (ir.LocalID, error) {
	obj, ok := fb.l.pkg.Info.Uses[ident]
	if !ok {
		return 0, fmt.Errorf("%s: unresolved identifier %s", fb.l.pos(ident), ident.Name)
	}
	v, ok := obj.(*types.Var)
	if !ok {
		return 0, fmt.Errorf("%s: identifier %s is not a variable", fb.l.pos(ident), ident.Name)
	}
	locID, ok := fb.locals[v]
	if !ok {
		return 0, fmt.Errorf("%s: non-local variable %s is not supported yet", fb.l.pos(ident), ident.Name)
	}
	return locID, nil
}

func (fb *funcBuilder) indexPlace(e *ast.IndexExpr) (ir.Index, error) {
	var base ir.Place
	switch t := fb.l.pkg.Info.TypeOf(e.X).Underlying().(type) {
	case *types.Pointer:
		if _, ok := t.Elem().Underlying().(*types.Array); !ok {
			return ir.Index{}, fmt.Errorf("%s: expected array pointer", fb.l.pos(e))
		}
		p, err := fb.evalExpr(e.X)
		if err != nil {
			return ir.Index{}, err
		}
		base = ir.Deref{Ptr: p}
	case *types.Array:
		ident, ok := e.X.(*ast.Ident)
		if !ok {
			return ir.Index{}, fmt.Errorf("%s: unsupported array base", fb.l.pos(e))
		}
		loc, err := fb.lookupLocal(ident)
		if err != nil {
			return ir.Index{}, err
		}
		base = ir.Local{Local: loc}
	default:
		return ir.Index{}, fmt.Errorf("%s: unsupported index base", fb.l.pos(e))
	}
	if fb.l.pkg.Info.Types[e.Index].Value == nil {
		return ir.Index{}, fmt.Errorf("%s: nonconstant index is unsupported", fb.l.pos(e.Index))
	}
	idx, err := fb.evalExpr(e.Index)
	return ir.Index{Base: base, Index: idx}, err
}

func (fb *funcBuilder) indexTraps(e *ast.IndexExpr, p ir.Index) {
	boolTy := fb.l.intern(ir.BoolType{})
	if d, ok := p.Base.(ir.Deref); ok {
		fb.nilTrap(e, d.Ptr)
	}
	// go/types checked this constant against the array length.
	fb.fn.Body = append(fb.fn.Body, ir.Trap{Origin: fb.origin(fb.l.spanOf(e)), Kind: ir.TrapBounds, Cond: ir.Const{Type: boolTy}})
}

func (fb *funcBuilder) evalExpr(expr ast.Expr) (ir.Operand, error) {
	tv, ok := fb.l.pkg.Info.Types[expr]
	if !ok {
		return nil, fmt.Errorf("%s: missing type info for %T", fb.l.pos(expr), expr)
	}
	tyID, err := fb.l.lowerType(tv.Type)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(expr), err)
	}

	if tv.Value != nil {
		return fb.constOperand(tyID, tv.Value)
	}

	switch e := expr.(type) {
	case *ast.SelectorExpr:
		p, err := fb.fieldPlace(e)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(e, p)
		return fb.load(e, tyID, p), nil
	case *ast.CallExpr:
		v, err := fb.call(e)
		if err != nil {
			return nil, err
		}
		if len(v) != 1 {
			return nil, fmt.Errorf("%s: expected single result", fb.l.pos(e))
		}
		return v[0], nil
	case *ast.StarExpr:
		v, err := fb.evalExpr(e.X)
		if err != nil {
			return nil, err
		}
		return fb.deref(e, tyID, v), nil
	case *ast.IndexExpr:
		p, err := fb.indexPlace(e)
		if err != nil {
			return nil, err
		}
		fb.indexTraps(e, p)
		return fb.load(e, tyID, p), nil
	case *ast.ParenExpr:
		return fb.evalExpr(e.X)

	case *ast.Ident:
		locID, err := fb.lookupLocal(e)
		if err != nil {
			return nil, err
		}
		return fb.load(e, tyID, ir.Local{Local: locID}), nil

	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			lhs, err := fb.evalExpr(e.X)
			if err != nil {
				return nil, err
			}
			return fb.shortCircuit(e, lhs, e.Op == token.LOR, func() (ir.Operand, error) { return fb.evalExpr(e.Y) })
		}
		op, err := lowerBinaryOp(e.Op)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(e), err)
		}
		if count, ok := fb.untypedShiftCount(op, e.Y); ok {
			lhs, err := fb.evalExpr(e.X)
			if err != nil {
				return nil, err
			}
			return fb.binary(e, op, tyID, lhs, count), nil
		}
		args, err := fb.orderedOperands([]ast.Expr{e.X, e.Y})
		if err != nil {
			return nil, err
		}
		return fb.binary(e, op, tyID, args[0], args[1]), nil

	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return fb.address(e.X, tyID)
		}
		if e.Op == token.ADD {
			return fb.evalExpr(e.X)
		}
		op, err := lowerUnaryOp(e.Op)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(e), err)
		}
		arg, err := fb.evalExpr(e.X)
		if err != nil {
			return nil, err
		}
		return fb.emitEval(e, op, tyID, arg), nil

	default:
		return nil, fmt.Errorf("%s: unsupported Go expression %T", fb.l.pos(expr), expr)
	}
}

// Go converts an untyped constant shift count to uint.
func (fb *funcBuilder) untypedShiftCount(op ir.Op, e ast.Expr) (ir.Operand, bool) {
	if op != ir.OpShl && op != ir.OpShr {
		return nil, false
	}
	tv := fb.l.pkg.Info.Types[e]
	b, ok := tv.Type.(*types.Basic)
	if !ok || b.Info()&types.IsUntyped == 0 || tv.Value == nil {
		return nil, false
	}
	count, ok := constant.Uint64Val(constant.ToInt(tv.Value))
	if !ok {
		return nil, false
	}
	return ir.Const{Type: fb.l.intern(ir.IntType{Bits: 64}), Int: new(big.Int).SetUint64(count)}, true
}

func (fb *funcBuilder) binary(e ast.Node, op ir.Op, tyID ir.TypeID, lhs, rhs ir.Operand) ir.Operand {
	if op == ir.OpShl || op == ir.OpShr {
		ty := fb.operandType(rhs)
		_, constant := rhs.(ir.Const)
		if !constant && fb.l.baseType(ty).(ir.IntType).Signed {
			fb.trap(e, ir.TrapNegativeShift, ir.OpLt, rhs, ir.Const{Type: ty, Int: big.NewInt(0)})
		}
	}
	if op == ir.OpQuo {
		fb.trap(e, ir.TrapDivZero, ir.OpEq, rhs, ir.Const{Type: tyID, Int: big.NewInt(0)})
	}
	return fb.emitEval(e, op, tyID, lhs, rhs)
}

func (fb *funcBuilder) constOperand(tyID ir.TypeID, val constant.Value) (ir.Operand, error) {
	switch fb.l.baseType(tyID).(type) {
	case ir.IntType:
		iv := constant.ToInt(val)
		if iv.Kind() != constant.Int {
			return nil, fmt.Errorf("non-integer constant %s", val)
		}
		switch raw := constant.Val(iv).(type) {
		case int64:
			return ir.Const{Type: tyID, Int: big.NewInt(raw)}, nil
		case *big.Int:
			return ir.Const{Type: tyID, Int: new(big.Int).Set(raw)}, nil
		default:
			return nil, fmt.Errorf("unexpected constant representation %T", raw)
		}
	case ir.BoolType:
		if val.Kind() != constant.Bool {
			return nil, fmt.Errorf("non-bool constant %s", val)
		}
		return ir.Const{Type: tyID, Bool: constant.BoolVal(val)}, nil
	default:
		return nil, fmt.Errorf("unsupported constant type ID %d", tyID)
	}
}

func lowerBinaryOp(tok token.Token) (ir.Op, error) {
	switch tok {
	case token.ADD:
		return ir.OpAdd, nil
	case token.SUB:
		return ir.OpSub, nil
	case token.MUL:
		return ir.OpMul, nil
	case token.QUO:
		return ir.OpQuo, nil
	case token.AND:
		return ir.OpAnd, nil
	case token.OR:
		return ir.OpOr, nil
	case token.XOR:
		return ir.OpXor, nil
	case token.AND_NOT:
		return ir.OpAndNot, nil
	case token.SHL:
		return ir.OpShl, nil
	case token.SHR:
		return ir.OpShr, nil
	case token.EQL:
		return ir.OpEq, nil
	case token.NEQ:
		return ir.OpNe, nil
	case token.LSS:
		return ir.OpLt, nil
	case token.LEQ:
		return ir.OpLe, nil
	case token.GTR:
		return ir.OpGt, nil
	case token.GEQ:
		return ir.OpGe, nil
	default:
		return "", fmt.Errorf("unsupported binary operator %s", tok)
	}
}

func lowerUnaryOp(tok token.Token) (ir.Op, error) {
	switch tok {
	case token.SUB:
		return ir.OpNeg, nil
	case token.XOR:
		return ir.OpCom, nil
	case token.NOT:
		return ir.OpNot, nil
	default:
		return "", fmt.Errorf("unsupported unary operator %s", tok)
	}
}

func (l *lowerer) lowerSpec(spec *frontend.VerificationSpec, suiteDefs []string) error {
	if len(spec.FuncLoopUnroll) > 0 {
		return fmt.Errorf("spec %s: func_loop_unroll is not supported yet", spec.ID)
	}
	if len(spec.Postconditions) == 0 {
		return fmt.Errorf("spec %s: postconditions must not be empty", spec.ID)
	}

	expect := strings.ToLower(strings.TrimSpace(spec.Expect))
	if expect == "" {
		expect = "unsat"
	}
	if expect != "unsat" && expect != "sat" {
		return fmt.Errorf("spec %s: invalid expect %q", spec.ID, spec.Expect)
	}

	checkSafety := true
	if spec.CheckSafety != nil {
		checkSafety = *spec.CheckSafety
	}

	loopFuel := spec.MaxLoopUnroll
	if loopFuel < 0 {
		return fmt.Errorf("spec %s: negative max_loop_unroll %d", spec.ID, loopFuel)
	}
	if loopFuel == 0 {
		loopFuel = 34 // must match the max_loop_unroll default in frontend.VerificationSpec
	}

	fb := l.newFuncBuilder(spec.ID, nil)

	type declSlot struct {
		local ir.LocalID
		ty    ir.TypeID
	}
	decls := make(map[string]declSlot, len(spec.Decls))
	// Serialize as [] rather than null, matching the golden JSON.
	binds := []ir.Bind{}

	for i := range spec.Decls {
		d := &spec.Decls[i]
		if d.Name == "_" {
			return fmt.Errorf("spec %s decls[%d].name: '_' is not a valid decl name", spec.ID, i)
		}
		tyID, err := l.lowerDeclType(spec.ID, i, d)
		if err != nil {
			return err
		}
		field := fmt.Sprintf("decls[%d]", i)
		valueTy := tyID
		ptr, isPtr := l.prog.Types[tyID].(ir.PointerType)
		if isPtr {
			valueTy = ptr.Elem
		}
		chosen := fb.allocValue(valueTy)
		locID := fb.addSpecLocal(d.Name, tyID)
		fb.fn.Body = append(fb.fn.Body, ir.Choose{Origin: fb.specOrigin(spec.ID, field), Dst: chosen})
		value := ir.Value{ID: chosen}
		if isPtr {
			p := fb.allocValue(tyID)
			fb.fn.Body = append(fb.fn.Body, ir.New{Origin: fb.specOrigin(spec.ID, field), Dst: p, Type: valueTy},
				ir.Assign{Origin: fb.specOrigin(spec.ID, field), Dst: ir.Deref{Ptr: ir.Value{ID: p}}, Src: value})
			value = ir.Value{ID: p}
		}
		fb.fn.Body = append(fb.fn.Body, ir.Assign{Origin: fb.specOrigin(spec.ID, field), Dst: ir.Local{Local: locID}, Src: value})
		decls[d.Name] = declSlot{local: locID, ty: tyID}
		binds, err = fb.bindDecl(binds, spec.ID, field, "pre_"+d.Name, tyID, value)
		if err != nil {
			return err
		}
	}

	// Capped so later post_ appends never write into the precondition binds.
	fb.lowerConds(spec.ID, "preconditions", spec.Preconditions, slices.Clip(binds),
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assume{Origin: o, Cond: c} })

	boundReturns := make(map[string]bool)
	for i, step := range spec.Steps {
		if err := validateSupportedStep(spec.ID, i, &step); err != nil {
			return err
		}
		calleeID, ok := l.funcIDs[resolveCall(l.pkg, step.Call)]
		if !ok {
			return fmt.Errorf("spec %s steps[%d]: unknown function %q", spec.ID, i, step.Call)
		}
		calleeFn := &l.prog.Funcs[calleeID]
		if (step.Receiver != "") != (calleeFn.Recv != nil) {
			return fmt.Errorf("spec %s steps[%d]: receiver mismatch", spec.ID, i)
		}
		args := step.Args
		if step.Receiver != "" {
			args = append([]string{step.Receiver}, args...)
		}
		if len(args) != len(calleeFn.Params) {
			return fmt.Errorf("spec %s steps[%d]: got %d args, %q expects %d",
				spec.ID, i, len(args), step.Call, len(calleeFn.Params))
		}
		if len(step.Returns) != 0 && len(step.Returns) != len(calleeFn.Results) {
			return fmt.Errorf("spec %s steps[%d]: returns count %d does not match %q result count %d",
				spec.ID, i, len(step.Returns), step.Call, len(calleeFn.Results))
		}

		stepField := fmt.Sprintf("steps[%d]", i)
		callArgs := make([]ir.Operand, len(args))
		for aIdx, argName := range args {
			slot, ok := decls[argName]
			if !ok {
				return fmt.Errorf("spec %s steps[%d].args[%d]: %q is not a declared variable",
					spec.ID, i, aIdx, argName)
			}
			wantTy := calleeFn.Locals[calleeFn.Params[aIdx]].Type
			if slot.ty != wantTy {
				return fmt.Errorf("spec %s steps[%d].args[%d]: type mismatch for %q",
					spec.ID, i, aIdx, argName)
			}
			argVal := fb.allocValue(slot.ty)
			fb.fn.Body = append(fb.fn.Body, ir.Load{
				Origin: fb.specOrigin(spec.ID, stepField),
				Dst:    argVal,
				Src:    ir.Local{Local: slot.local},
			})
			callArgs[aIdx] = ir.Value{ID: argVal}
		}

		dsts := make([]ir.ValueID, len(calleeFn.Results))
		for j, ty := range calleeFn.Results {
			dsts[j] = fb.allocValue(ty)
		}

		fb.fn.Body = append(fb.fn.Body, ir.Call{
			Origin: fb.specOrigin(spec.ID, stepField),
			Dsts:   dsts,
			Callee: ir.Callee{Kind: ir.CalleeFunc, Func: calleeID},
			Args:   callArgs,
		})
		for j, name := range step.Returns {
			if name == "" || name == "_" {
				continue
			}
			if boundReturns[name] {
				return fmt.Errorf("spec %s steps[%d]: duplicate return binding %q", spec.ID, i, name)
			}
			boundReturns[name] = true
			var err error
			binds, err = fb.bindDecl(binds, spec.ID, stepField, "post_"+name, calleeFn.Results[j], ir.Value{ID: dsts[j]})
			if err != nil {
				return err
			}
		}
	}

	for i, d := range spec.Decls {
		slot := decls[d.Name]
		prefix := "post_" + d.Name
		// Preserve scalar harnesses when the postcondition only names step results.
		if _, ok := l.prog.Types[slot.ty].(ir.PointerType); !ok && (boundReturns[d.Name] || !slices.ContainsFunc(spec.Postconditions, func(text string) bool { return strings.Contains(text, prefix) })) {
			continue
		}
		field := fmt.Sprintf("decls[%d]", i)
		v := fb.allocValue(slot.ty)
		fb.fn.Body = append(fb.fn.Body, ir.Load{Origin: fb.specOrigin(spec.ID, field), Dst: v, Src: ir.Local{Local: slot.local}})
		var err error
		binds, err = fb.bindDecl(binds, spec.ID, field, prefix, slot.ty, ir.Value{ID: v})
		if err != nil {
			return err
		}
	}
	fb.lowerConds(spec.ID, "postconditions", spec.Postconditions, binds,
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assert{Origin: o, Cond: c} })

	harnessFuncID := ir.FuncID(len(l.prog.Funcs))
	l.prog.Funcs = append(l.prog.Funcs, fb.fn)
	var defs []ir.RawDef
	for i, text := range suiteDefs {
		defs = append(defs, ir.RawDef{Text: text, Spec: ir.SpecPath{Spec: spec.ID, Field: fmt.Sprintf("suite.smt_defs[%d]", i)}})
	}
	for i, text := range spec.SMTDefs {
		defs = append(defs, ir.RawDef{Text: text, Spec: ir.SpecPath{Spec: spec.ID, Field: fmt.Sprintf("smt_defs[%d]", i)}})
	}
	l.prog.Specs = append(l.prog.Specs, ir.Spec{
		SMTDefs:     defs,
		ID:          spec.ID,
		Description: spec.Description,
		Harness:     harnessFuncID,
		Expect:      expect,
		CheckSafety: checkSafety,
		SkipInit:    spec.SkipInit,
		LoopFuel:    loopFuel,
	})
	return nil
}

func validateSupportedStep(specID string, idx int, st *frontend.CallStep) error {
	switch {
	case st.CloneFrom != "" || st.CloneTo != "":
		return fmt.Errorf("spec %s steps[%d]: clone_from/clone_to is not supported yet", specID, idx)
	case st.SetArraySlot != "":
		return fmt.Errorf("spec %s steps[%d]: set_array_slot is not supported yet", specID, idx)
	case st.GetArraySlot != "":
		return fmt.Errorf("spec %s steps[%d]: get_array_slot is not supported yet", specID, idx)
	case st.SetField != "" || st.FieldValue != "":
		return fmt.Errorf("spec %s steps[%d]: set_field is not supported yet", specID, idx)
	case st.SlotIndex != "" || st.SlotValue != "":
		return fmt.Errorf("spec %s steps[%d]: slot_index/slot_value is not supported yet", specID, idx)
	case st.Call == "":
		return fmt.Errorf("spec %s steps[%d]: missing call target", specID, idx)
	default:
		return nil
	}
}

func (fb *funcBuilder) bindDecl(binds []ir.Bind, spec, field, name string, ty ir.TypeID, v ir.Value) ([]ir.Bind, error) {
	ptr, ok := fb.l.prog.Types[ty].(ir.PointerType)
	if !ok {
		return append(binds, ir.Bind{Name: name, Val: v}), nil
	}
	base := fb.l.baseType(ptr.Elem)
	arr, ok := base.(ir.ArrayType)
	if !ok {
		return nil, fmt.Errorf("spec %s %s: unsupported pointer binding", spec, field)
	}
	dst := fb.allocValue(ptr.Elem)
	fb.fn.Body = append(fb.fn.Body, ir.Load{Origin: fb.specOrigin(spec, field), Dst: dst, Src: ir.Deref{Ptr: v}})
	intTy := fb.l.intern(ir.IntType{Bits: 64, Signed: true})
	return append(binds, ir.Bind{Name: name + "_ptr", Val: v}, ir.Bind{Name: name + "_elems_arr", Val: ir.Value{ID: dst}}, ir.Bind{Name: name + "_elems_len", Val: ir.Const{Type: intTy, Int: big.NewInt(arr.Len)}}), nil
}
