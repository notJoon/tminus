package lower

import (
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

var unaryOps = map[token.Token]ir.Op{
	token.SUB: ir.OpNeg,
	token.XOR: ir.OpCom,
	token.NOT: ir.OpNot,
}

func (fb *funcBuilder) evalExpr(expr ast.Expr) (ir.Operand, error) {
	expr = ast.Unparen(expr)
	tv, ok := fb.l.pkg.Info.Types[expr]
	if !ok {
		return nil, fmt.Errorf("%s: missing type info for %T", fb.l.pos(expr), expr)
	}
	if tv.IsNil() {
		return untypedNil(), nil
	}
	tyID, err := fb.l.types.lower(tv.Type)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(expr), err)
	}
	if tv.Value != nil {
		return fb.constOperand(tyID, tv.Value)
	}

	switch e := expr.(type) {
	case *ast.Ident, *ast.StarExpr, *ast.SelectorExpr, *ast.IndexExpr:
		p, err := fb.place(e)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(e, p)
		return fb.load(e, tyID, p.Place), nil
	case *ast.TypeAssertExpr:
		vals, err := fb.assertion(e, false)
		if err != nil {
			return nil, err
		}
		return vals[0], nil
	case *ast.CompositeLit:
		switch base := fb.l.types.base(tyID).(type) {
		case ir.StructType:
			return fb.structLiteral(e, tyID, tv.Type.Underlying().(*types.Struct))
		case ir.ArrayType:
			if len(e.Elts) == 0 {
				return fb.load(e, tyID, fb.tempLocal(tyID)), nil
			}
		case ir.SliceType:
			return fb.sliceLiteral(e, tyID, base.Elem)
		}
		return nil, fmt.Errorf("%s: unsupported composite literal", fb.l.pos(e))
	case *ast.SliceExpr:
		return fb.arraySlice(e, tyID)
	case *ast.CallExpr:
		v, err := fb.call(e)
		if err != nil {
			return nil, err
		}
		if len(v) != 1 {
			return nil, fmt.Errorf("%s: expected single result", fb.l.pos(e))
		}
		return v[0], nil
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			lhs, err := fb.evalExpr(e.X)
			if err != nil {
				return nil, err
			}
			return fb.shortCircuit(e, lhs, e.Op == token.LOR, func() (ir.Operand, error) { return fb.evalExpr(e.Y) })
		}
		op := binaryOps[e.Op]
		if op == "" {
			return nil, fmt.Errorf("%s: unsupported binary operator %s", fb.l.pos(e), e.Op)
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
		if op == ir.OpEq || op == ir.OpNe {
			return fb.equality(e, op, tyID, args[0], args[1])
		}
		return fb.binary(e, op, tyID, args[0], args[1]), nil
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return fb.address(e.X, tyID)
		}
		if e.Op == token.ADD {
			return fb.evalExpr(e.X)
		}
		op, ok := unaryOps[e.Op]
		if !ok {
			return nil, fmt.Errorf("%s: unsupported unary operator %s", fb.l.pos(e), e.Op)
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

func (fb *funcBuilder) sliceLiteral(e *ast.CompositeLit, sliceTy, elemTy ir.TypeID) (ir.Operand, error) {
	for _, elt := range e.Elts {
		if _, keyed := elt.(*ast.KeyValueExpr); keyed {
			return nil, fmt.Errorf("%s: unsupported keyed slice literal", fb.l.pos(elt))
		}
	}
	values, err := fb.orderedOperands(e.Elts)
	if err != nil {
		return nil, err
	}
	n := int64(len(values))
	arrTy := fb.l.types.intern(ir.ArrayType{Len: n, Elem: elemTy})
	ptrTy := fb.l.types.intern(ir.PointerType{Elem: arrTy})
	arrPtr := fb.allocValue(ptrTy)
	fb.emit(ir.New{Origin: fb.at(e), Dst: arrPtr, Type: arrTy})
	idxTy := fb.l.types.int64Type()
	sliceElemGoType := fb.l.pkg.Info.TypeOf(e).Underlying().(*types.Slice).Elem()
	for i, v := range values {
		coerced, err := fb.coerceAt(e.Elts[i], v, sliceElemGoType)
		if err != nil {
			return nil, err
		}
		idx := ir.Const{Type: idxTy, Int: big.NewInt(int64(i))}
		p := ir.Index{Base: ir.Deref{Ptr: ir.Value{ID: arrPtr}}, Index: idx}
		fb.emit(ir.Assign{Origin: fb.at(e.Elts[i]), Dst: p, Src: coerced})
	}
	lo := ir.Const{Type: idxTy, Int: big.NewInt(0)}
	hi := ir.Const{Type: idxTy, Int: big.NewInt(n)}
	return fb.emitEval(e, ir.OpSlice, sliceTy, ir.Value{ID: arrPtr}, lo, hi), nil
}

func (fb *funcBuilder) lowerMake(c *ast.CallExpr) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	goTy := info.TypeOf(c)
	if _, ok := goTy.Underlying().(*types.Slice); !ok {
		return nil, fmt.Errorf("%s: unsupported make type %s", fb.l.pos(c), goTy)
	}
	if len(c.Args) < 2 || len(c.Args) > 3 {
		return nil, fmt.Errorf("%s: unsupported make arity", fb.l.pos(c))
	}
	sliceTy, err := fb.l.types.lower(goTy)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
	}
	constNonNeg := func(e ast.Expr) (int64, bool, error) {
		v := info.Types[e].Value
		if v == nil {
			return 0, false, nil
		}
		n, ok := constant.Int64Val(constant.ToInt(v))
		if !ok || n < 0 {
			return 0, true, fmt.Errorf("%s: invalid make length %s", fb.l.pos(e), v)
		}
		return n, true, nil
	}
	length, lenConst, err := constNonNeg(c.Args[1])
	if err != nil {
		return nil, err
	}
	capacity, capConst := length, lenConst
	if len(c.Args) == 3 {
		capacity, capConst, err = constNonNeg(c.Args[2])
		if err != nil {
			return nil, err
		}
		if lenConst && capConst && capacity < length {
			return nil, fmt.Errorf("%s: make capacity %d smaller than length %d", fb.l.pos(c), capacity, length)
		}
	}
	idxTy := fb.l.types.int64Type()
	if lenConst && capConst {
		elemTy := fb.l.types.base(sliceTy).(ir.SliceType).Elem
		arrTy := fb.l.types.intern(ir.ArrayType{Len: capacity, Elem: elemTy})
		ptrTy := fb.l.types.intern(ir.PointerType{Elem: arrTy})
		arrPtr := fb.allocValue(ptrTy)
		fb.emit(ir.New{Origin: fb.at(c), Dst: arrPtr, Type: arrTy})
		lo := ir.Const{Type: idxTy, Int: big.NewInt(0)}
		hi := ir.Const{Type: idxTy, Int: big.NewInt(length)}
		return []ir.Operand{fb.emitEval(c, ir.OpSlice, sliceTy, ir.Value{ID: arrPtr}, lo, hi)}, nil
	}
	// Dynamic length/capacity make([]T, len [, cap]): emit builtin "make".
	makeArgs, err := fb.orderedOperands(c.Args[1:])
	if err != nil {
		return nil, err
	}
	boolTy := fb.l.types.boolType()
	zero := ir.Const{Type: idxTy, Int: big.NewInt(0)}
	for i, arg := range makeArgs {
		if fb.operandType(arg) != idxTy {
			makeArgs[i] = fb.emitEval(c.Args[1+i], ir.OpConvert, idxTy, arg)
		}
	}
	fb.emit(ir.Trap{Origin: fb.at(c), Kind: ir.TrapBounds, Cond: fb.emitEval(c, ir.OpLt, boolTy, makeArgs[0], zero)})
	if len(makeArgs) == 2 {
		fb.emit(ir.Trap{Origin: fb.at(c), Kind: ir.TrapBounds, Cond: fb.emitEval(c, ir.OpLt, boolTy, makeArgs[1], makeArgs[0])})
	}
	dst := fb.allocValue(sliceTy)
	fb.emit(ir.Call{Origin: fb.at(c), Callee: ir.Callee{Kind: ir.CalleeBuiltin, Name: "make"}, Args: makeArgs, Dsts: []ir.ValueID{dst}})
	return []ir.Operand{ir.Value{ID: dst}}, nil
}

func (fb *funcBuilder) structLiteral(e *ast.CompositeLit, ty ir.TypeID, st *types.Struct) (ir.Operand, error) {
	// Evaluate every initializer in source order, including fields omitted from the IR.
	exprs := slices.Clone(e.Elts)
	for i, elem := range exprs {
		if keyed, ok := elem.(*ast.KeyValueExpr); ok {
			exprs[i] = keyed.Value
		}
	}
	values, err := fb.orderedOperands(exprs)
	if err != nil {
		return nil, err
	}
	dst := fb.tempLocal(ty)
	for i, value := range values {
		fieldIndex := i
		if keyed, ok := e.Elts[i].(*ast.KeyValueExpr); ok {
			key := keyed.Key.(*ast.Ident)
			for fieldIndex = 0; fieldIndex < st.NumFields(); fieldIndex++ {
				if st.Field(fieldIndex).Name() == key.Name {
					break
				}
			}
			if fieldIndex == st.NumFields() {
				return nil, fmt.Errorf("%s: unknown struct field %s", fb.l.pos(key), key.Name)
			}
		}
		field := st.Field(fieldIndex)
		index := fb.l.types.fieldIndex(st, fieldIndex)
		if index < 0 || field.Name() == "_" {
			continue
		}
		elem := exprs[i]
		src, err := fb.coerceAt(elem, value, field.Type())
		if err != nil {
			return nil, err
		}
		fb.emit(ir.Assign{Origin: fb.at(elem), Dst: ir.FieldOf{Base: dst, Field: index}, Src: src})
	}
	return fb.load(e, ty, dst), nil
}

func (fb *funcBuilder) exprList(es []ast.Expr) ([]ir.Operand, error) {
	if len(es) == 1 {
		switch x := ast.Unparen(es[0]).(type) {
		case *ast.TypeAssertExpr:
			if _, tuple := fb.l.pkg.Info.TypeOf(x).(*types.Tuple); tuple {
				return fb.assertion(x, true)
			}
		case *ast.CallExpr:
			if fb.l.pkg.Info.Types[x].Value == nil {
				return fb.call(x)
			}
		}
	}
	return fb.orderedOperands(es)
}

// Go converts an untyped constant shift count to uint.
func (fb *funcBuilder) untypedShiftCount(op ir.Op, e ast.Expr) (ir.Operand, bool) {
	if (op != ir.OpShl && op != ir.OpShr) || e == nil {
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
	return ir.Const{Type: fb.l.types.uint64Type(), Int: new(big.Int).SetUint64(count)}, true
}

func (fb *funcBuilder) binary(e ast.Node, op ir.Op, tyID ir.TypeID, lhs, rhs ir.Operand) ir.Operand {
	if op == ir.OpShl || op == ir.OpShr {
		ty := fb.operandType(rhs)
		if _, constant := rhs.(ir.Const); !constant && fb.l.types.base(ty).(ir.IntType).Signed {
			fb.trap(e, ir.TrapNegativeShift, ir.OpLt, rhs, ir.Const{Type: ty, Int: big.NewInt(0)})
		}
	}
	if op == ir.OpQuo || op == ir.OpRem {
		fb.trap(e, ir.TrapDivZero, ir.OpEq, rhs, ir.Const{Type: tyID, Int: big.NewInt(0)})
	}
	return fb.emitEval(e, op, tyID, lhs, rhs)
}

func (b *irBuilder) constOperand(tyID ir.TypeID, val constant.Value) (ir.Operand, error) {
	switch b.l.types.base(tyID).(type) {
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
	case ir.StringType:
		return ir.Const{Type: tyID, StringHex: hex.EncodeToString([]byte(constant.StringVal(val)))}, nil
	case ir.BoolType:
		if val.Kind() != constant.Bool {
			return nil, fmt.Errorf("non-bool constant %s", val)
		}
		return ir.Const{Type: tyID, Bool: constant.BoolVal(val)}, nil
	default:
		return nil, fmt.Errorf("unsupported constant type ID %d", tyID)
	}
}

// aggregateBase resolves the struct or array receiver of a field or index place:
// either a pointer expression (dereferenced) or an addressable place.
func (fb *funcBuilder) aggregateBase(x ast.Expr) (ir.Place, error) {
	if _, ok := fb.l.pkg.Info.TypeOf(x).Underlying().(*types.Pointer); ok {
		ptr, err := fb.evalExpr(x)
		return ir.Deref{Ptr: ptr}, err
	}
	if !fb.l.pkg.Info.Types[x].Addressable() {
		v, err := fb.evalExpr(x)
		if err != nil {
			return nil, err
		}
		p := fb.tempLocal(fb.operandType(v))
		fb.emit(ir.Assign{Origin: fb.at(x), Dst: p, Src: v})
		return p, nil
	}
	p, err := fb.place(x)
	return p.Place, err
}

type loweredPlace struct {
	ir.Place
	arrayLen int64
}

func (fb *funcBuilder) indexPlace(e *ast.IndexExpr) (loweredPlace, error) {
	t := fb.l.pkg.Info.TypeOf(e.X).Underlying()
	if _, ok := t.(*types.Slice); ok {
		args, err := fb.orderedOperands([]ast.Expr{e.X, e.Index})
		if err != nil {
			return loweredPlace{}, err
		}
		return loweredPlace{Place: ir.SliceIndex{Slice: args[0], Index: args[1]}}, nil
	}
	ptr, indirect := t.(*types.Pointer)
	if indirect {
		t = ptr.Elem().Underlying()
	}
	array, ok := t.(*types.Array)
	if !ok {
		return loweredPlace{}, fmt.Errorf("%s: unsupported index base", fb.l.pos(e))
	}
	if indirect {
		args, err := fb.orderedOperands([]ast.Expr{e.X, e.Index})
		if err != nil {
			return loweredPlace{}, err
		}
		return loweredPlace{ir.Index{Base: ir.Deref{Ptr: args[0]}, Index: args[1]}, array.Len()}, nil
	}
	base, err := fb.aggregateBase(e.X)
	if err != nil {
		return loweredPlace{}, err
	}
	idx, err := fb.evalExpr(e.Index)
	return loweredPlace{ir.Index{Base: base, Index: idx}, array.Len()}, err
}

// arraySlice handles two-index slices on arrays, array pointers, and slices.
func (fb *funcBuilder) arraySlice(e *ast.SliceExpr, ty ir.TypeID) (ir.Operand, error) {
	if e.Slice3 {
		return nil, fmt.Errorf("%s: expected two-index array slice", fb.l.pos(e))
	}
	base := fb.l.pkg.Info.TypeOf(e.X)
	if _, isSlice := base.Underlying().(*types.Slice); isSlice {
		exprs := []ast.Expr{e.X}
		if e.Low != nil {
			exprs = append(exprs, e.Low)
		}
		if e.High != nil {
			exprs = append(exprs, e.High)
		}
		args, err := fb.orderedOperands(exprs)
		if err != nil {
			return nil, err
		}
		idxTy := fb.l.types.int64Type()
		boolTy := fb.l.types.boolType()
		for i := 1; i < len(args); i++ {
			if fb.operandType(args[i]) != idxTy {
				args[i] = fb.emitEval(exprs[i], ir.OpConvert, idxTy, args[i])
			}
		}
		sl := args[0]
		zero := ir.Const{Type: idxTy, Int: big.NewInt(0)}
		var lo ir.Operand = zero
		if e.Low != nil {
			lo = args[1]
		}
		var hi ir.Operand
		if e.High == nil {
			hi = fb.emitEval(e, ir.OpLen, idxTy, sl)
		} else {
			hi = args[len(args)-1]
		}
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpLt, boolTy, lo, zero)})
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpLt, boolTy, hi, lo)})
		if e.High != nil {
			capacity := fb.emitEval(e, ir.OpCap, idxTy, sl)
			fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpGt, boolTy, hi, capacity)})
		}
		return fb.emitEval(e, ir.OpSlice, ty, sl, lo, hi), nil
	}
	ptr, indirect := base.Underlying().(*types.Pointer)
	if indirect {
		base = ptr.Elem()
	}
	array, ok := base.Underlying().(*types.Array)
	if !ok {
		return nil, fmt.Errorf("%s: expected two-index array slice", fb.l.pos(e))
	}
	bounds := [2]constant.Value{constant.MakeInt64(0), constant.MakeInt64(array.Len())}
	for i, expr := range []ast.Expr{e.Low, e.High} {
		if expr != nil {
			v := fb.l.pkg.Info.Types[expr].Value
			if v == nil {
				return nil, fmt.Errorf("%s: nonconstant slice bound", fb.l.pos(expr))
			}
			bounds[i] = v
		}
	}
	ptrTy, err := fb.l.types.lower(types.NewPointer(base))
	if err != nil {
		return nil, err
	}
	var addr ir.Operand
	if indirect {
		addr, err = fb.evalExpr(e.X)
		if err == nil {
			fb.nilTrap(e, addr)
		}
	} else {
		addr, err = fb.address(e.X, ptrTy)
	}
	if err != nil {
		return nil, err
	}
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: ir.Const{Type: fb.l.types.boolType()}})
	idx := fb.l.types.int64Type()
	lo, err := fb.constOperand(idx, bounds[0])
	if err != nil {
		return nil, err
	}
	hi, err := fb.constOperand(idx, bounds[1])
	if err != nil {
		return nil, err
	}
	return fb.emitEval(e, ir.OpSlice, ty, addr, lo, hi), nil
}

func (fb *funcBuilder) fieldPlace(e *ast.SelectorExpr) (ir.Place, error) {
	sel := fb.l.pkg.Info.Selections[e]
	if sel == nil || sel.Kind() != types.FieldVal {
		return nil, fmt.Errorf("%s: unsupported field selection", fb.l.pos(e))
	}
	base, err := fb.aggregateBase(e.X)
	if err != nil {
		return nil, err
	}
	base, _, err = fb.selectionPath(e, base, sel.Recv(), sel.Index())
	return base, err
}

func (b *irBuilder) selectionPath(n ast.Node, base ir.Place, t types.Type, path []int) (ir.Place, types.Type, error) {
	for i, index := range path {
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			if i > 0 {
				ty, err := b.l.types.lower(t)
				if err != nil {
					return nil, nil, err
				}
				b.placeTraps(n, loweredPlace{Place: base})
				base = ir.Deref{Ptr: b.load(n, ty, base)}
			}
			t = ptr.Elem()
		}
		st := t.Underlying().(*types.Struct)
		projected := b.l.types.fieldIndex(st, index)
		if projected < 0 {
			return nil, nil, fmt.Errorf("missing selected field %s", st.Field(index).Name())
		}
		base = ir.FieldOf{Base: base, Field: projected}
		t = st.Field(index).Type()
	}
	return base, t, nil
}

func (fb *funcBuilder) place(e ast.Expr) (loweredPlace, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		loc, err := fb.lookupLocal(x)
		return loweredPlace{Place: ir.Local{Local: loc}}, err
	case *ast.StarExpr:
		v, err := fb.evalExpr(x.X)
		return loweredPlace{Place: ir.Deref{Ptr: v}}, err
	case *ast.SelectorExpr:
		p, err := fb.fieldPlace(x)
		return loweredPlace{Place: p}, err
	case *ast.IndexExpr:
		return fb.indexPlace(x)
	default:
		return loweredPlace{}, fmt.Errorf("%s: unsupported assignment target %T", fb.l.pos(e), e)
	}
}

func (b *irBuilder) placeTraps(n ast.Node, place loweredPlace) {
	switch dst := ir.Root(place.Place).(type) {
	case ir.Deref:
		b.nilTrap(n, dst.Ptr)
	case ir.SliceIndex:
		u64 := b.l.types.uint64Type()
		length := b.emitEval(n, ir.OpLen, b.l.types.int64Type(), dst.Slice)
		limit := b.emitEval(n, ir.OpConvert, u64, length)
		index := b.emitEval(n, ir.OpConvert, u64, dst.Index)
		bad := b.emitEval(n, ir.OpGe, b.l.types.boolType(), index, limit)
		b.emit(ir.Trap{Origin: b.at(n), Kind: ir.TrapBounds, Cond: bad})
	case ir.Index:
		boolTy := b.l.types.boolType()
		b.placeTraps(n, loweredPlace{Place: dst.Base})
		var cond ir.Operand = ir.Const{Type: boolTy}
		if _, constant := dst.Index.(ir.Const); !constant {
			// A negative Go index converts to a uint64 above any array length.
			u64 := b.l.types.uint64Type()
			idx := b.emitEval(n, ir.OpConvert, u64, dst.Index)
			cond = b.emitEval(n, ir.OpGe, boolTy, idx, ir.Const{Type: u64, Int: big.NewInt(place.arrayLen)})
		}
		b.emit(ir.Trap{Origin: b.at(n), Kind: ir.TrapBounds, Cond: cond})
	}
}

func (fb *funcBuilder) address(e ast.Expr, ty ir.TypeID) (ir.Operand, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		elem := fb.l.types.base(ty).(ir.PointerType).Elem
		base := fb.l.types.base(elem)
		if _, st := base.(ir.StructType); st && len(x.Elts) > 0 {
			value, err := fb.evalExpr(x)
			if err != nil {
				return nil, err
			}
			dst := fb.allocValue(ty)
			ptr := ir.Value{ID: dst}
			fb.emit(ir.New{Origin: fb.at(x), Dst: dst, Type: elem}, ir.Assign{Origin: fb.at(x), Dst: ir.Deref{Ptr: ptr}, Src: value})
			return ptr, nil
		}
		_, array := base.(ir.ArrayType)
		if len(x.Elts) == 0 || array {
			dst := fb.allocValue(ty)
			fb.emit(ir.New{Origin: fb.at(e), Dst: dst, Type: elem})
			if len(x.Elts) == 0 {
				return ir.Value{ID: dst}, nil
			}
			values, err := fb.orderedOperands(x.Elts)
			if err != nil {
				return nil, err
			}
			idxTy := fb.l.types.int64Type()
			for i, v := range values {
				idx := ir.Const{Type: idxTy, Int: big.NewInt(int64(i))}
				p := ir.Index{Base: ir.Deref{Ptr: ir.Value{ID: dst}}, Index: idx}
				fb.emit(ir.Assign{Origin: fb.at(x.Elts[i]), Dst: p, Src: v})
			}
			return ir.Value{ID: dst}, nil
		}
	case *ast.Ident, *ast.SelectorExpr:
		p, err := fb.place(e)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(e, p)
		dst := fb.allocValue(ty)
		fb.emit(ir.AddrOf{Origin: fb.at(e), Dst: dst, Src: p.Place})
		return ir.Value{ID: dst}, nil
	case *ast.StarExpr:
		p, err := fb.place(x)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(x, p)
		return p.Place.(ir.Deref).Ptr, nil
	}
	return nil, fmt.Errorf("%s: unsupported addressable expression %T", fb.l.pos(e), e)
}

func isSyncMutexOp(f *types.Func) bool {
	if f == nil || f.Pkg() == nil || f.Pkg().Path() != "sync" {
		return false
	}
	sig, ok := f.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	recv := sig.Recv().Type()
	if ptr, ok := recv.(*types.Pointer); ok {
		recv = ptr.Elem()
	}
	named, ok := recv.(*types.Named)
	if !ok {
		return false
	}
	switch named.Obj().Name() {
	case "Mutex":
		return f.Name() == "Lock" || f.Name() == "Unlock"
	case "RWMutex":
		switch f.Name() {
		case "Lock", "Unlock", "RLock", "RUnlock":
			return true
		}
	}
	return false
}

// A value receiver only needs the traps from taking its address. A pointer
// receiver must also be checked for nil when the mutex method executes.
func (fb *funcBuilder) evalMutexReceiver(c *ast.CallExpr, sel *ast.SelectorExpr) (ir.Operand, error) {
	selection := fb.l.pkg.Info.Selections[sel]
	if selection == nil || selection.Kind() != types.MethodVal {
		return nil, fmt.Errorf("%s: unsupported mutex method expression", fb.l.pos(c))
	}
	if addr, _ := recvMode(fb.l.pkg.Info, sel); addr && len(selection.Index()) == 1 {
		p, err := fb.place(sel.X)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(sel.X, p)
		return nil, nil
	}
	want := selection.Obj().Type().(*types.Signature).Recv().Type()
	return fb.evalReceiver(c, sel, want)
}

func isPanicFormatCall(f *types.Func) bool {
	if f == nil || f.Pkg() == nil {
		return false
	}
	switch f.Pkg().Path() {
	case "fmt":
		switch f.Name() {
		case "Sprintf", "Sprint", "Errorf":
			return true
		}
	case "errors":
		return f.Name() == "New"
	case "strconv":
		switch f.Name() {
		case "Itoa", "FormatInt", "FormatUint", "FormatBool":
			return true
		}
	}
	return false
}

// shortcut: reject aggregates until recursive fmt method dispatch is modeled.
func safeFormatArg(t types.Type) bool {
	for _, name := range []string{"String", "Error", "Format", "GoString"} {
		if method, _, _ := types.LookupFieldOrMethod(t, false, nil, name); method != nil {
			return false
		}
	}
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	_, scalar := t.Underlying().(*types.Basic)
	return scalar
}

// evalPanicPayload evaluates the argument to panic(...) for side effects and
// traps while allowing string formatting/concatenation whose result is
// immediately discarded by TrapPanic.
func (fb *funcBuilder) evalPanicPayload(expr ast.Expr) error {
	expr = ast.Unparen(expr)
	info := fb.l.pkg.Info
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		if e.Op == token.ADD && isString(info.TypeOf(e)) {
			if err := fb.evalPanicPayload(e.X); err != nil {
				return err
			}
			return fb.evalPanicPayload(e.Y)
		}
	case *ast.CallExpr:
		if info.Types[e.Fun].IsType() && len(e.Args) == 1 && isString(info.TypeOf(e)) {
			return fb.evalPanicPayload(e.Args[0])
		}
		f, _ := calleeFunc(info, e.Fun)
		if isPanicFormatCall(f) {
			for _, arg := range e.Args {
				if f.Pkg().Path() == "fmt" && !safeFormatArg(info.TypeOf(arg)) {
					return fmt.Errorf("%s: unsupported panic formatting of %s: may invoke user methods", fb.l.pos(arg), info.TypeOf(arg))
				}
				if err := fb.evalPanicPayload(arg); err != nil {
					return err
				}
			}
			return nil
		}
	}
	_, err := fb.evalExpr(expr)
	return err
}

func calleeFunc(info *types.Info, fun ast.Expr) (*types.Func, *ast.SelectorExpr) {
	switch x := ast.Unparen(fun).(type) {
	case *ast.Ident:
		f, _ := info.Uses[x].(*types.Func)
		return f, nil
	case *ast.SelectorExpr:
		f, _ := info.Uses[x.Sel].(*types.Func)
		return f, x
	default:
		return nil, nil
	}
}

func (fb *funcBuilder) call(c *ast.CallExpr) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	if info.Types[c.Fun].IsType() {
		ty, err := fb.l.types.lower(info.TypeOf(c))
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		v, err := fb.evalExpr(c.Args[0])
		if err != nil {
			return nil, err
		}
		if isUntypedNil(v) {
			return []ir.Operand{ir.Const{Type: ty}}, nil
		}
		if _, ok := fb.l.types.base(ty).(ir.InterfaceType); ok {
			v, err = fb.coerceAt(c, v, info.TypeOf(c))
			if err != nil {
				return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
			}
			return []ir.Operand{v}, nil
		}
		if _, ok := fb.l.types.base(ty).(ir.IntType); !ok && !isString(info.TypeOf(c)) {
			return nil, fmt.Errorf("%s: unsupported conversion", fb.l.pos(c))
		}
		return []ir.Operand{fb.emitEval(c, ir.OpConvert, ty, v)}, nil
	}

	switch builtin := builtinName(info, c.Fun); builtin {
	case "len", "cap":
		argTy := info.TypeOf(c.Args[0])
		if _, ok := argTy.Underlying().(*types.Slice); !ok && !(builtin == "len" && isString(argTy)) {
			return nil, fmt.Errorf("%s: unsupported nonconstant %s of %s", fb.l.pos(c), builtin, argTy)
		}
		value, err := fb.evalExpr(c.Args[0])
		if err != nil {
			return nil, err
		}
		ty, err := fb.l.types.lower(info.TypeOf(c))
		if err != nil {
			return nil, err
		}
		return []ir.Operand{fb.emitEval(c, ir.Op(builtin), ty, value)}, nil
	case "panic":
		if err := fb.evalPanicPayload(c.Args[0]); err != nil {
			return nil, err
		}
		fb.emit(ir.Trap{Origin: fb.at(c), Kind: ir.TrapPanic, Cond: ir.Const{Type: fb.l.types.boolType(), Bool: true}})
		return nil, nil
	case "make":
		return fb.lowerMake(c)
	case "copy":
		args, err := fb.orderedOperands(c.Args)
		if err != nil {
			return nil, err
		}
		dst := fb.allocValue(fb.l.types.int64Type())
		fb.emit(ir.Call{Origin: fb.at(c), Callee: ir.Callee{Kind: ir.CalleeBuiltin, Name: "copy"}, Args: args, Dsts: []ir.ValueID{dst}})
		return []ir.Operand{ir.Value{ID: dst}}, nil
	}

	f, sel := calleeFunc(info, c.Fun)
	if isSyncMutexOp(f) {
		ptr, err := fb.evalMutexReceiver(c, sel)
		if err != nil {
			return nil, err
		}
		if ptr != nil {
			fb.nilTrap(c, ptr)
		}
		return nil, nil
	}
	if f == nil {
		return nil, fmt.Errorf("%s: unsupported call target", fb.l.pos(c))
	}
	// A false premise in an ordinary call panics, as it does in Go.
	if intrinsic(f) == "Assume" {
		if len(c.Args) != 1 {
			return nil, fmt.Errorf("%s: Assume requires one bool argument", fb.l.pos(c))
		}
		v, err := fb.evalExpr(c.Args[0])
		if err != nil {
			return nil, err
		}
		bad := fb.emitEval(c, ir.OpNot, fb.l.types.boolType(), v)
		fb.emit(ir.Trap{Origin: fb.at(c), Kind: ir.TrapPanic, Cond: bad})
		return nil, nil
	}
	if intrinsic(f) != "" || fb.l.isHarnessRoot(f) {
		return nil, fmt.Errorf("%s: %s can only be used as a harness entry point or top-level verification statement", fb.l.pos(c), f.FullName())
	}
	var recvSel *ast.SelectorExpr
	if sel != nil && info.Selections[sel] != nil {
		if info.Selections[sel].Kind() != types.MethodVal {
			return nil, fmt.Errorf("%s: unsupported method selection", fb.l.pos(sel))
		}
		recvSel = sel
	}

	sig := f.Type().(*types.Signature)
	if sig.Variadic() && (f.Pkg() == fb.l.pkg.Pkg || recvSel != nil && types.IsInterface(info.TypeOf(recvSel.X))) {
		return nil, fmt.Errorf("%s: variadic call to %s requires packing arguments into a callee slice (#8)", fb.l.pos(c), f.FullName())
	}
	var callee ir.Callee
	switch {
	case recvSel != nil && types.IsInterface(info.TypeOf(recvSel.X)):
		var err error
		callee, err = fb.l.dispatch(c, info.Selections[recvSel])
		if err != nil {
			return nil, err
		}
	case fb.l.funcIDs[f.Origin()] != 0:
		callee = ir.Callee{Kind: ir.CalleeFunc, Func: fb.l.funcIDs[f.Origin()]}
	case f.Pkg() != nil && f.Pkg().Path() == "math/bits":
		callee = ir.Callee{Kind: ir.CalleeIntrinsic, Name: "bits." + f.Name()}
		if _, ok := ir.BitsSignature(callee.Name); !ok {
			callee = ir.Callee{Kind: ir.CalleeExtern, Name: callName(fb.l.pkg, f)}
		}
	case f.Pkg() != nil && f.Pkg() != fb.l.pkg.Pkg:
		callee = ir.Callee{Kind: ir.CalleeExtern, Name: callName(fb.l.pkg, f)}
	default:
		return nil, fmt.Errorf("%s: unsupported call to %s", fb.l.pos(c), f.FullName())
	}

	if callee.Kind == ir.CalleeIface || callee.Kind == ir.CalleeExtern {
		if fb.l.rootMode == rootHarness {
			return nil, fmt.Errorf("%s: Go harness requires a modeled body for %s", fb.l.pos(c), f.FullName())
		}
		callee.Contract = fb.l.contractIDs[f.Origin()]
	}
	args := []ir.Operand{}
	if recvSel != nil {
		v, err := fb.evalReceiver(c, recvSel, sig.Recv().Type())
		if err != nil {
			return nil, err
		}
		args = append(args, v)
	}
	vs, err := fb.exprList(c.Args)
	if err != nil {
		return nil, err
	}
	last := sig.Params().Len() - 1
	for i, v := range vs {
		t := sig.Params().At(min(i, last)).Type()
		if sig.Variadic() && i >= last && !c.Ellipsis.IsValid() {
			t = t.(*types.Slice).Elem()
		}
		vs[i], err = fb.coerceAt(c, v, t)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
	}
	args = append(args, vs...)
	if callee.Kind == ir.CalleeIface {
		fb.nilTrap(c, args[0])
	}

	dsts := make([]ir.ValueID, sig.Results().Len())
	results := make([]ir.Operand, len(dsts))
	for i := range dsts {
		ty, err := fb.l.types.lower(sig.Results().At(i).Type())
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		dsts[i] = fb.allocValue(ty)
		results[i] = ir.Value{ID: dsts[i]}
	}
	fb.emit(ir.Call{Origin: fb.at(c), Callee: callee, Args: args, Dsts: dsts})
	return results, nil
}

// prepareDeferredCall evaluates the deferred call's receiver and arguments
// immediately at the defer site, saves them in temp locals, and returns a
// closure that emits the call in the function's LIFO return epilogue.
func (fb *funcBuilder) prepareDeferredCall(s *ast.DeferStmt) (func() error, error) {
	c := s.Call
	info := fb.l.pkg.Info
	f, sel := calleeFunc(info, c.Fun)
	if f == nil {
		return nil, fmt.Errorf("%s: unsupported deferred call target", fb.l.pos(c))
	}
	if intrinsic(f) != "" || fb.l.isHarnessRoot(f) {
		return nil, fmt.Errorf("%s: unsupported deferred call to %s", fb.l.pos(c), f.FullName())
	}
	var recvSel *ast.SelectorExpr
	if sel != nil && info.Selections[sel] != nil {
		if info.Selections[sel].Kind() != types.MethodVal {
			return nil, fmt.Errorf("%s: unsupported method selection", fb.l.pos(sel))
		}
		recvSel = sel
	}
	sig := f.Type().(*types.Signature)
	if sig.Variadic() && (f.Pkg() == fb.l.pkg.Pkg || recvSel != nil && types.IsInterface(info.TypeOf(recvSel.X))) {
		return nil, fmt.Errorf("%s: variadic call to %s requires packing arguments into a callee slice (#8)", fb.l.pos(c), f.FullName())
	}
	var callee ir.Callee
	switch {
	case recvSel != nil && types.IsInterface(info.TypeOf(recvSel.X)):
		var err error
		callee, err = fb.l.dispatch(c, info.Selections[recvSel])
		if err != nil {
			return nil, err
		}
	case fb.l.funcIDs[f.Origin()] != 0:
		callee = ir.Callee{Kind: ir.CalleeFunc, Func: fb.l.funcIDs[f.Origin()]}
	case f.Pkg() != nil && f.Pkg().Path() != fb.l.pkg.Pkg.Path():
		callee = ir.Callee{Kind: ir.CalleeExtern, Name: callName(fb.l.pkg, f)}
	default:
		return nil, fmt.Errorf("%s: unsupported deferred call to %s", fb.l.pos(c), f.FullName())
	}
	if callee.Kind == ir.CalleeIface || callee.Kind == ir.CalleeExtern {
		if fb.l.rootMode == rootHarness {
			return nil, fmt.Errorf("%s: Go harness requires a modeled body for %s", fb.l.pos(c), f.FullName())
		}
		callee.Contract = fb.l.contractIDs[f.Origin()]
	}
	args := []ir.Operand{}
	if recvSel != nil {
		v, err := fb.evalReceiver(c, recvSel, sig.Recv().Type())
		if err != nil {
			return nil, err
		}
		args = append(args, v)
	}
	vs, err := fb.exprList(c.Args)
	if err != nil {
		return nil, err
	}
	last := sig.Params().Len() - 1
	for i, v := range vs {
		t := sig.Params().At(min(i, last)).Type()
		if sig.Variadic() && i >= last && !c.Ellipsis.IsValid() {
			t = t.(*types.Slice).Elem()
		}
		vs[i], err = fb.coerceAt(c, v, t)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
	}
	args = append(args, vs...)

	// Snapshot evaluated arguments into fresh locals at the defer site.
	savedLocals := make([]ir.LocalID, len(args))
	for i, a := range args {
		loc := fb.addLocalDecl("", fb.operandType(a), nil)
		fb.emit(ir.Assign{Origin: fb.at(s), Dst: ir.Local{Local: loc}, Src: a})
		savedLocals[i] = loc
	}
	resTypes := make([]ir.TypeID, sig.Results().Len())
	for i := range resTypes {
		ty, err := fb.l.types.lower(sig.Results().At(i).Type())
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		resTypes[i] = ty
	}
	return func() error {
		callArgs := make([]ir.Operand, len(savedLocals))
		for i, loc := range savedLocals {
			callArgs[i] = fb.load(c, fb.fn.Locals[loc].Type, ir.Local{Local: loc})
		}
		if callee.Kind == ir.CalleeIface {
			fb.nilTrap(c, callArgs[0])
		}
		dsts := make([]ir.ValueID, len(resTypes))
		for i, ty := range resTypes {
			dsts[i] = fb.allocValue(ty)
		}
		fb.emit(ir.Call{Origin: fb.at(c), Callee: callee, Args: callArgs, Dsts: dsts})
		return nil
	}, nil
}

func (fb *funcBuilder) evalReceiver(c *ast.CallExpr, recvSel *ast.SelectorExpr, want types.Type) (ir.Operand, error) {
	ty, err := fb.l.types.lower(want)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
	}
	if err := fb.order.checkReceiver(recvSel, c.Args); err != nil {
		return nil, err
	}
	recv := recvSel.X
	sel := fb.l.pkg.Info.Selections[recvSel]
	if path := sel.Index()[:len(sel.Index())-1]; len(path) > 0 {
		base, err := fb.aggregateBase(recv)
		if err != nil {
			return nil, err
		}
		base, t, err := fb.selectionPath(c, base, sel.Recv(), path)
		if err != nil {
			return nil, err
		}
		return fb.adaptReceiver(c, base, t, want)
	}
	addr, deref := recvMode(fb.l.pkg.Info, recvSel)
	if addr {
		return fb.address(recv, ty)
	}
	v, err := fb.evalExpr(recv)
	if err != nil || !deref {
		return v, err
	}
	fb.nilTrap(recv, v)
	return fb.load(recv, ty, ir.Deref{Ptr: v}), nil
}

func (b *irBuilder) adaptReceiver(n ast.Node, base ir.Place, t, want types.Type) (ir.Operand, error) {
	ty, err := b.l.types.lower(want)
	if err != nil {
		return nil, err
	}
	b.placeTraps(n, loweredPlace{Place: base})
	got, err := b.l.types.lower(t)
	if err != nil {
		return nil, err
	}
	if got == ty {
		return b.load(n, ty, base), nil
	}
	if _, ok := want.(*types.Pointer); ok {
		dst := b.allocValue(ty)
		b.emit(ir.AddrOf{Origin: b.at(n), Dst: dst, Src: base})
		return ir.Value{ID: dst}, nil
	}
	ptr := b.load(n, got, base)
	b.nilTrap(n, ptr)
	return b.load(n, ty, ir.Deref{Ptr: ptr}), nil
}
