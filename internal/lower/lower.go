// Package lower lowers Go functions and suite specs into an ir.Program.
// Specs become harness functions with assume and assert statements.
package lower

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/format"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// Lower translates a type-checked Go package and suite spec into an unchecked ir.Program.
func Lower(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (*ir.Program, error) {
	if pkg == nil {
		return nil, errors.New("nil TypedPackage")
	}
	if suite == nil {
		return nil, errors.New("nil SuiteSpec")
	}
	suite, err := suite.Validated()
	if err != nil {
		return nil, err
	}
	selection, err := Select(pkg, suite)
	if err != nil {
		return nil, err
	}
	return LowerSelected(pkg, suite, selection)
}

// LowerSelected translates the declarations selected for a validated suite.
func LowerSelected(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec, selection Selection) (*ir.Program, error) {
	l := &lowerer{
		contractIDs:      selection.contractIDs,
		fields:           maps.Clone(selection.fields),
		basics:           selection.basics,
		worlds:           selection.worlds,
		methods:          selection.methods,
		dispatchIDs:      make(map[dispatchKey]ir.FuncID),
		distinctBasicIDs: selection.usesInterfaces || len(selection.worlds.explicit) > 0,
		goTypes:          map[ir.TypeID]types.Type{},
		prog: ir.Program{
			Version:         ir.Version,
			ContractTargets: selection.contractTargets,
			Funcs:           []ir.Func{{Name: "global_init"}},
			TypeLabels:      map[ir.TypeID]string{},
		},
		basicIDs:   map[types.BasicKind]ir.TypeID{},
		interfaces: map[types.Type]ir.TypeID{},
		pkg:        pkg,
		fileIDs:    make(map[*token.File]ir.FileID, len(pkg.Files)),
		funcIDs:    make(map[*types.Func]ir.FuncID),
		structs:    make(map[*types.Struct]ir.TypeID),
		named:      make(map[*types.Named]ir.TypeID),
		typeIDs:    make(map[ir.Type]ir.TypeID),
	}
	l.worlds.inferred = maps.Clone(selection.worlds.inferred)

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
	for _, obj := range selection.Decls {
		switch d := obj.(type) {
		case *types.Func:
			if err := l.lowerFuncDecl(selection.nodes[obj].(*ast.FuncDecl), selection.bodies[obj]); err != nil {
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

	l.prog.Funcs = append(l.prog.Funcs, l.dispatchers...)
	for i := range suite.Specs {
		if err := l.lowerSpec(&suite.Specs[i], suite.SMTDefs, selection.specs[i]); err != nil {
			return nil, err
		}
	}
	if err := l.finishInterfaces(); err != nil {
		return nil, err
	}
	return &l.prog, nil
}

type lowerer struct {
	contractIDs      map[*types.Func]*ir.ContractID
	basics           map[*types.Basic]bool
	goTypes          map[ir.TypeID]types.Type
	basicIDs         map[types.BasicKind]ir.TypeID
	methods          methodUses
	worlds           worldCache
	dispatchIDs      map[dispatchKey]ir.FuncID
	distinctBasicIDs bool
	interfaces       map[types.Type]ir.TypeID
	dispatchers      []ir.Func
	fields           fieldUses
	pkg              *frontend.TypedPackage
	prog             ir.Program
	fileIDs          map[*token.File]ir.FileID
	funcIDs          map[*types.Func]ir.FuncID
	named            map[*types.Named]ir.TypeID
	structs          map[*types.Struct]ir.TypeID
	typeIDs          map[ir.Type]ir.TypeID // structural keys contain only scalar fields
}

func (l *lowerer) pos(n ast.Node) token.Position    { return l.posOf(n.Pos()) }
func (l *lowerer) posOf(p token.Pos) token.Position { return l.pkg.Fset.PositionFor(p, false) }
func (l *lowerer) boolType() ir.TypeID              { return l.intern(ir.BoolType{}) }
func (l *lowerer) baseType(id ir.TypeID) ir.Type    { return l.prog.Types[l.prog.Underlying(id)] }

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

func (l *lowerer) intern(t ir.Type) ir.TypeID {
	if id, ok := l.typeIDs[t]; ok {
		return id
	}
	id := ir.TypeID(len(l.prog.Types))
	l.prog.Types = append(l.prog.Types, t)
	l.typeIDs[t] = id
	return id
}

func (l *lowerer) lowerType(t types.Type) (ir.TypeID, error) {
	t = types.Unalias(types.Default(t))
	id, err := l.typeID(t)
	if err == nil {
		l.goTypes[id] = t
	}
	return id, err
}

func (l *lowerer) typeID(t types.Type) (ir.TypeID, error) {
	switch t := t.(type) {
	case *types.Named:
		if _, cached := l.named[t]; !cached && t.TypeArgs().Len() > 0 {
			if other, ok := identicalKey(l.named, t); ok {
				t = other
			}
		}
		if id, ok := l.named[t]; ok {
			if id < 0 {
				id = ir.TypeID(len(l.prog.Types))
				l.prog.Types = append(l.prog.Types, nil)
				l.named[t] = id
			}
			return id, nil
		}
		switch t.Underlying().(type) {
		case *types.Signature, *types.Array, *types.Slice, *types.Basic, *types.Struct, *types.Interface:
		default:
			return 0, fmt.Errorf("unsupported named type %s", t)
		}
		l.named[t] = -1
		var (
			base ir.TypeID
			err  error
		)
		switch u := t.Underlying().(type) {
		case *types.Interface:
			base, err = l.lowerInterface(t, u)
		case *types.Signature:
			base = l.intern(ir.ExternalType{Name: "func"})
		default:
			base, err = l.lowerType(u)
		}
		if err != nil {
			return 0, err
		}
		named := ir.NamedType{Name: t.Obj().Name(), Underlying: base}
		id := l.named[t]
		if id < 0 {
			id = ir.TypeID(len(l.prog.Types))
			l.prog.Types = append(l.prog.Types, named)
			l.named[t] = id
		} else {
			l.prog.Types[id] = named
		}
		return id, nil
	case *types.Interface:
		return l.lowerInterface(t, t)
	case *types.Struct:
		if other, ok := identicalKey(l.structs, t); ok {
			return l.structs[other], nil
		}
		projection := l.fields.projection(t)
		fields := []ir.Field{}
		for i := range t.NumFields() {
			if projection[i] < 0 {
				continue
			}
			f := t.Field(i)
			id, err := l.lowerType(f.Type())
			if err != nil {
				return 0, fmt.Errorf("%s: struct field %s: %w", l.posOf(f.Pos()), f.Name(), err)
			}
			fields = append(fields, ir.Field{Name: f.Name(), Type: id})
		}
		id := ir.TypeID(len(l.prog.Types))
		l.prog.Types = append(l.prog.Types, ir.StructType{Fields: fields})
		l.structs[t] = id
		return id, nil
	case *types.Array:
		if _, ok := t.Elem().Underlying().(*types.Basic); !ok {
			return 0, fmt.Errorf("unsupported array element type %s", t.Elem())
		}
		elem, err := l.lowerType(t.Elem())
		if err != nil {
			return 0, err
		}
		return l.intern(ir.ArrayType{Len: t.Len(), Elem: elem}), nil
	case *types.Slice:
		if _, ok := t.Elem().Underlying().(*types.Basic); !ok {
			return 0, fmt.Errorf("unsupported slice element type %s", t.Elem())
		}
		elem, err := l.lowerType(t.Elem())
		if err != nil {
			return 0, err
		}
		return l.intern(ir.SliceType{Elem: elem}), nil
	case *types.Pointer:
		elem, err := l.lowerType(t.Elem())
		if err != nil {
			return 0, err
		}
		return l.intern(ir.PointerType{Elem: elem}), nil
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return l.intern(ir.StringType{}), nil
		}
		if t.Kind() == types.Bool {
			return l.boolType(), nil
		}
		if t.Info()&types.IsInteger != 0 {
			bits := int(types.SizesFor("gc", "amd64").Sizeof(t)) * 8
			integer := ir.IntType{Bits: bits, Signed: t.Info()&types.IsUnsigned == 0}
			// Go distinguishes these from machine words even on 64-bit targets.
			if l.distinctBasicIDs && (t.Kind() == types.Int64 || t.Kind() == types.Uint64 || t.Kind() == types.Uintptr) {
				if id, ok := l.basicIDs[t.Kind()]; ok {
					return id, nil
				}
				id := ir.TypeID(len(l.prog.Types))
				l.prog.Types = append(l.prog.Types, integer)
				l.basicIDs[t.Kind()] = id
				return id, nil
			}
			return l.intern(integer), nil
		}
	}
	return 0, fmt.Errorf("unsupported Go type %s", t)
}

func (l *lowerer) hashFuncDecl(decl *ast.FuncDecl) (string, error) {
	var buf bytes.Buffer
	if err := format.Node(&buf, l.pkg.Fset, decl); err != nil {
		return "", fmt.Errorf("format func %s: %w", decl.Name.Name, err)
	}
	sum := sha256.Sum256(buf.Bytes())
	return hex.EncodeToString(sum[:]), nil
}

func (l *lowerer) lowerFuncDecl(decl *ast.FuncDecl, body bool) error {
	name := decl.Name.Name
	if name == "init" {
		return fmt.Errorf("%s: package init functions are not supported yet", l.pos(decl))
	}
	if body && decl.Body == nil {
		return fmt.Errorf("%s: func %s: bodyless functions are not supported", l.pos(decl), name)
	}

	obj, ok := l.pkg.Info.Defs[decl.Name].(*types.Func)
	if !ok {
		return fmt.Errorf("%s: func %s: missing type info", l.pos(decl), name)
	}
	sig := obj.Type().(*types.Signature)
	if sig.Variadic() {
		return fmt.Errorf("%s: func %s: variadic parameter requires packing arguments into a callee slice (#8)", l.pos(decl), name)
	}

	fb := &funcBuilder{
		irBuilder:   l.newIRBuilder(name, l.spanOf(decl)),
		locals:      make(map[*types.Var]ir.LocalID),
		labels:      make(map[string]ir.LabelID),
		resultTypes: sig.Results(),
	}
	fb.fn.Contract = l.contractIDs[obj.Origin()]
	fb.resultTypes = sig.Results()
	if body {
		fb.order = newEffectAnalyzer(l.pkg, decl.Body)
	}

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
		name = callName(l.pkg, obj)
		fb.fn.Name = name
		fields = append(slices.Clone(decl.Recv.List), fields...)
	}
	for _, field := range fields {
		if len(field.Names) == 0 {
			ty, err := l.lowerType(l.pkg.Info.TypeOf(field.Type))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(field), err)
			}
			fb.fn.Params = append(fb.fn.Params, fb.addLocalDecl("", ty, nil))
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

	if !body {
		l.prog.Funcs = append(l.prog.Funcs, fb.fn)
		return nil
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

// irBuilder emits IR statements, values, and local declarations for one IR function.
// Shared by Go functions, synthetic interface dispatchers, and spec harnesses.
type irBuilder struct {
	l        *lowerer
	fn       ir.Func
	nextStmt ir.StmtID
}

// newIRBuilder starts slices empty rather than nil so they serialize as []
// and the golden JSON stays stable.
func (l *lowerer) newIRBuilder(name string, span *ir.Span) irBuilder {
	return irBuilder{
		l: l,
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

func (b *irBuilder) origin(span *ir.Span) ir.Origin {
	id := b.nextStmt
	b.nextStmt++
	return ir.Origin{Stmt: id, Span: span}
}

func (b *irBuilder) at(n ast.Node) ir.Origin { return b.origin(b.l.spanOf(n)) }
func (b *irBuilder) emit(stmts ...ir.Stmt)   { b.fn.Body = append(b.fn.Body, stmts...) }

func (b *irBuilder) emitEval(n ast.Node, op ir.Op, ty ir.TypeID, args ...ir.Operand) ir.Operand {
	dst := b.allocValue(ty)
	b.emit(ir.Eval{Origin: b.at(n), Dst: dst, Op: op, Args: args, Type: ty})
	return ir.Value{ID: dst}
}

func (b *irBuilder) emitIf(n ast.Node, c ir.Operand, then, els ir.Block) {
	b.emit(ir.If{Origin: b.at(n), Cond: c, Then: then, Else: els})
}

func (b *irBuilder) capture(lower func() error) (ir.Block, error) {
	outer := b.fn.Body
	b.fn.Body = nil
	err := lower()
	block := b.fn.Body
	b.fn.Body = outer
	return block, err
}

func (b *irBuilder) shortCircuit(n ast.Node, left ir.Operand, or bool, right func() (ir.Operand, error)) (ir.Operand, error) {
	ty := b.l.types.boolType()
	tmp := b.tempLocal(ty)
	assign := func(v ir.Operand) ir.Assign { return ir.Assign{Origin: b.at(n), Dst: tmp, Src: v} }
	rhs, err := b.capture(func() error {
		v, err := right()
		if err == nil {
			b.emit(assign(v))
		}
		return err
	})
	if err != nil {
		return nil, err
	}
	fixed := ir.Block{assign(ir.Const{Type: ty, Bool: or})}
	if or {
		b.emitIf(n, left, fixed, rhs)
	} else {
		b.emitIf(n, left, rhs, fixed)
	}
	return b.load(n, ty, tmp), nil
}

func (b *irBuilder) loadAt(o ir.Origin, ty ir.TypeID, src ir.Place) ir.Value {
	dst := b.allocValue(ty)
	b.emit(ir.Load{Origin: o, Dst: dst, Src: src})
	return ir.Value{ID: dst}
}

func (b *irBuilder) load(n ast.Node, ty ir.TypeID, src ir.Place) ir.Operand {
	return b.loadAt(b.at(n), ty, src)
}

func (b *irBuilder) trap(n ast.Node, k ir.TrapKind, op ir.Op, lhs, rhs ir.Operand) {
	b.trapAt(b.at(n), k, op, lhs, rhs)
}

func (b *irBuilder) trapAt(o ir.Origin, k ir.TrapKind, op ir.Op, lhs, rhs ir.Operand) {
	ty := b.l.types.boolType()
	dst := b.allocValue(ty)
	b.emit(ir.Eval{Origin: o, Dst: dst, Op: op, Type: ty, Args: []ir.Operand{lhs, rhs}})
	trap := b.origin(o.Span)
	trap.Spec = o.Spec
	fb.emit(ir.Trap{Origin: trap, Kind: k, Cond: ir.Value{ID: dst}})
}

func (b *irBuilder) nilTrap(n ast.Node, p ir.Operand) {
	b.trap(n, ir.TrapNilDeref, ir.OpEq, p, ir.Const{Type: b.operandType(p)})
}

func (b *irBuilder) addLocalDecl(name string, tyID ir.TypeID, span *ir.Span) ir.LocalID {
	id := ir.LocalID(len(b.fn.Locals))
	b.fn.Locals = append(b.fn.Locals, ir.LocalDecl{Name: name, Type: tyID, Span: span})
	return id
}

func (b *irBuilder) tempLocal(tyID ir.TypeID) ir.Local {
	return ir.Local{Local: b.addLocalDecl("", tyID, nil)}
}

func (b *irBuilder) allocValue(ty ir.TypeID) ir.ValueID {
	id := ir.ValueID(len(b.fn.Values))
	b.fn.Values = append(b.fn.Values, ty)
	return id
}

func (b *irBuilder) operandType(v ir.Operand) ir.TypeID {
	if c, ok := v.(ir.Const); ok {
		return c.Type
	}
	return b.fn.Values[v.(ir.Value).ID]
}

// funcBuilder lowers one Go source function body into IR.
type funcBuilder struct {
	irBuilder
	order       *effectAnalyzer
	locals      map[*types.Var]ir.LocalID
	labels      map[string]ir.LabelID
	results     []ir.LocalID
	resultTypes *types.Tuple
	inLoop      bool
	breakTo     breakTo
}

func (fb *funcBuilder) addLocal(v *types.Var, span *ir.Span) (ir.LocalID, error) {
	tyID, err := fb.l.types.lower(v.Type())
	if err != nil {
		return 0, err
	}
	id := fb.addLocalDecl(v.Name(), tyID, span)
	fb.locals[v] = id
	return id, nil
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
