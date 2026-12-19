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

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/frontend"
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

	if e, ok := expr.(*ast.IndexExpr); ok {
		if table := fb.table(e); table != nil {
			vals, err := fb.tableLookup(e, table)
			if err != nil {
				return nil, err
			}
			return vals[0], nil
		}
		if s, ok := callclosure.ConstStringIndexValue(fb.l.pkg.Info, e.X); ok {
			return fb.constStringIndex(e, s)
		}
		if frontend.IsString(fb.l.pkg.Info.TypeOf(e.X)) {
			return fb.stringIndex(e)
		}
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
			ptrTy, err := fb.l.types.lower(types.NewPointer(tv.Type))
			if err != nil {
				return nil, err
			}
			ptr, err := fb.address(e, ptrTy)
			if err != nil {
				return nil, err
			}
			return fb.load(e, tyID, ir.Deref{Ptr: ptr}), nil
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
		op := callclosure.BinaryOp(e.Op)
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
	ptrTy, arrTy, err := fb.l.types.backingArray(fb.l.pkg.Info.TypeOf(e), n)
	if err != nil {
		return nil, err
	}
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

func (fb *funcBuilder) requireSlice(e ast.Expr, val ir.Operand) (ir.SliceType, error) {
	slice, ok := fb.l.types.base(fb.operandType(val)).(ir.SliceType)
	if !ok {
		return slice, fmt.Errorf("%s: unsupported opaque slice operation on %s", fb.l.pos(e), fb.l.pkg.Info.TypeOf(e))
	}
	return slice, nil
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
	if _, ok := fb.l.types.base(sliceTy).(ir.SliceType); !ok {
		return nil, fmt.Errorf("%s: unsupported make type %s", fb.l.pos(c), goTy)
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
		return fb.lowerConstMake(c, goTy, sliceTy, idxTy, length, capacity)
	}
	return fb.lowerDynamicMake(c, sliceTy, idxTy)
}

func (fb *funcBuilder) lowerConstMake(c *ast.CallExpr, goTy types.Type, sliceTy, idxTy ir.TypeID, length, capacity int64) ([]ir.Operand, error) {
	ptrTy, arrTy, err := fb.l.types.backingArray(goTy, capacity)
	if err != nil {
		return nil, err
	}
	arrPtr := fb.allocValue(ptrTy)
	fb.emit(ir.New{Origin: fb.at(c), Dst: arrPtr, Type: arrTy})
	lo := ir.Const{Type: idxTy, Int: big.NewInt(0)}
	hi := ir.Const{Type: idxTy, Int: big.NewInt(length)}
	return []ir.Operand{fb.emitEval(c, ir.OpSlice, sliceTy, ir.Value{ID: arrPtr}, lo, hi)}, nil
}

func (fb *funcBuilder) lowerDynamicMake(c *ast.CallExpr, sliceTy, idxTy ir.TypeID) ([]ir.Operand, error) {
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

func (b *irBuilder) structEquality(n ast.Node, op ir.Op, result ir.TypeID, st ir.StructType, x, y ir.Operand) (ir.Operand, error) {
	// Keep both evaluated operands stable across all field loads.
	left, right := b.tempLocal(b.operandType(x)), b.tempLocal(b.operandType(y))
	b.emit(ir.Assign{Origin: b.at(n), Dst: left, Src: x})
	b.emit(ir.Assign{Origin: b.at(n), Dst: right, Src: y})
	var cmp ir.Operand
	for i, f := range st.Fields {
		if f.Name == "_" {
			continue
		}
		compare := func() (ir.Operand, error) {
			a := b.load(n, f.Type, ir.FieldOf{Base: left, Field: i})
			c := b.load(n, f.Type, ir.FieldOf{Base: right, Field: i})
			return b.equality(n, op, result, a, c)
		}
		var err error
		if cmp == nil {
			cmp, err = compare()
		} else {
			cmp, err = b.shortCircuit(n, cmp, op == ir.OpNe, compare)
		}
		if err != nil {
			return nil, err
		}
	}
	if cmp == nil {
		return ir.Const{Type: result, Bool: op == ir.OpEq}, nil
	}
	return cmp, nil
}

func (fb *funcBuilder) exprList(es []ast.Expr) ([]ir.Operand, error) {
	if len(es) == 1 {
		switch x := ast.Unparen(es[0]).(type) {
		case *ast.IndexExpr:
			if _, tuple := fb.l.pkg.Info.TypeOf(x).(*types.Tuple); tuple {
				if table := fb.table(x); table != nil {
					return fb.tableLookup(x, table)
				}
			}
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

// Each independent scalar read can observe any boundary between sibling calls.
func (fb *funcBuilder) orderedOperands(es []ast.Expr) ([]ir.Operand, error) {
	vals := make([]ir.Operand, len(es))
	plan, planErr := fb.order.PlanOperands(es)
	slots := make(map[int]ir.Local)
	for i, operand := range plan {
		if !operand.Snapshot {
			continue
		}
		e := es[i]
		v, err := fb.evalExpr(e)
		if err != nil {
			return nil, err
		}
		slot := fb.tempLocal(fb.operandType(v))
		slots[i] = slot
		fb.emit(ir.Assign{Origin: fb.at(e), Dst: slot, Src: v})
	}
	if planErr != nil {
		return nil, planErr
	}

	for i, e := range es {
		if _, ok := slots[i]; ok {
			continue
		}
		v, err := fb.evalExpr(e)
		if err != nil {
			return nil, err
		}
		vals[i] = v
		if len(slots) == 0 || !plan[i].HasCall {
			continue
		}
		for j, read := range es {
			slot, ok := slots[j]
			if !ok {
				continue
			}
			v, err := fb.evalExpr(read)
			if err != nil {
				return nil, err
			}
			dst := fb.allocValue(fb.l.types.boolType())
			fb.emit(ir.Choose{Origin: fb.at(read), Dst: dst})
			fb.emitIf(read, ir.Value{ID: dst}, ir.Block{ir.Assign{Origin: fb.at(read), Dst: slot, Src: v}}, nil)
		}
	}
	for i, e := range es {
		if slot, ok := slots[i]; ok {
			vals[i] = fb.load(e, fb.fn.Locals[slot.Local].Type, slot)
		}
	}
	return vals, nil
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
		if _, isConst := rhs.(ir.Const); !isConst && fb.l.types.base(ty).(ir.IntType).Signed {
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
		if _, err := fb.requireSlice(e.X, args[0]); err != nil {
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

func (fb *funcBuilder) constStringIndex(e *ast.IndexExpr, s string) (ir.Operand, error) {
	idx, err := fb.evalExpr(e.Index)
	if err != nil {
		return nil, err
	}
	byteTy, err := fb.l.types.lower(fb.l.pkg.Info.TypeOf(e))
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(e), err)
	}
	boolTy := fb.l.types.boolType()
	if len(s) == 0 {
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapBounds, Cond: ir.Const{Type: boolTy, Bool: true}})
		return ir.Const{Type: byteTy, Int: big.NewInt(0)}, nil
	}
	if c, isConst := idx.(ir.Const); isConst {
		if c.Int == nil || c.Int.Sign() < 0 || c.Int.Cmp(big.NewInt(int64(len(s)))) >= 0 {
			fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapBounds, Cond: ir.Const{Type: boolTy, Bool: true}})
			return ir.Const{Type: byteTy, Int: big.NewInt(0)}, nil
		}
		return ir.Const{Type: byteTy, Int: big.NewInt(int64(s[c.Int.Int64()]))}, nil
	}
	u64 := fb.l.types.uint64Type()
	uIdx := fb.emitEval(e, ir.OpConvert, u64, idx)
	bad := fb.emitEval(e, ir.OpGe, boolTy, uIdx, ir.Const{Type: u64, Int: big.NewInt(int64(len(s)))})
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapBounds, Cond: bad})
	arrTy, err := fb.l.types.lower(types.NewArray(types.Typ[types.Byte], int64(len(s))))
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(e), err)
	}
	arr := fb.tempLocal(arrTy)
	idxTy := fb.l.types.int64Type()
	for i := range len(s) {
		if s[i] == 0 {
			continue
		}
		p := ir.Index{Base: arr, Index: ir.Const{Type: idxTy, Int: big.NewInt(int64(i))}}
		fb.emit(ir.Assign{Origin: fb.at(e), Dst: p, Src: ir.Const{Type: byteTy, Int: big.NewInt(int64(s[i]))}})
	}
	return fb.load(e, byteTy, ir.Index{Base: arr, Index: idx}), nil
}

func (fb *funcBuilder) stringIndex(e *ast.IndexExpr) (ir.Operand, error) {
	args, err := fb.orderedOperands([]ast.Expr{e.X, e.Index})
	if err != nil {
		return nil, err
	}
	str, idx := args[0], args[1]
	idxTy := fb.l.types.int64Type()
	boolTy := fb.l.types.boolType()
	length := fb.emitEval(e, ir.OpLen, idxTy, str)
	zero := ir.Const{Type: idxTy, Int: big.NewInt(0)}
	if rawTy, ok := fb.l.types.base(fb.operandType(idx)).(ir.IntType); ok && !rawTy.Signed && rawTy.Bits == 64 {
		// uint64 (including named uint64) values above MaxInt64 exceed any Go string length.
		maxInt := ir.Const{Type: fb.operandType(idx), Int: big.NewInt(1<<63 - 1)}
		tooBig := fb.emitEval(e, ir.OpGt, boolTy, idx, maxInt)
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapBounds, Cond: tooBig})
		idx = fb.emitEval(e.Index, ir.OpConvert, idxTy, idx)
	} else {
		if fb.operandType(idx) != idxTy {
			idx = fb.emitEval(e.Index, ir.OpConvert, idxTy, idx)
		}
		neg := fb.emitEval(e, ir.OpLt, boolTy, idx, zero)
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapBounds, Cond: neg})
	}
	oob := fb.emitEval(e, ir.OpGe, boolTy, idx, length)
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapBounds, Cond: oob})
	byteTy, err := fb.l.types.lower(fb.l.pkg.Info.TypeOf(e))
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(e), err)
	}
	return fb.emitEval(e, ir.OpStrIndex, byteTy, str, idx), nil
}

// arraySlice handles two-index slices on arrays, array pointers, slices, and strings.
func (fb *funcBuilder) arraySlice(e *ast.SliceExpr, ty ir.TypeID) (ir.Operand, error) {
	if e.Slice3 {
		return nil, fmt.Errorf("%s: expected two-index array slice", fb.l.pos(e))
	}
	base := fb.l.pkg.Info.TypeOf(e.X)
	if frontend.IsString(base) {
		return fb.sliceString(e, ty)
	}
	if _, isSlice := base.Underlying().(*types.Slice); isSlice {
		return fb.reslice(e, ty)
	}
	return fb.sliceArray(e, base, ty)
}

func (fb *funcBuilder) sliceString(e *ast.SliceExpr, ty ir.TypeID) (ir.Operand, error) {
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
	str := args[0]
	zero := ir.Const{Type: idxTy, Int: big.NewInt(0)}
	var lo ir.Operand = zero
	if e.Low != nil {
		lo = args[1]
	}
	length := fb.emitEval(e, ir.OpLen, idxTy, str)
	var hi ir.Operand = length
	if e.High != nil {
		hi = args[len(args)-1]
	}
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpLt, boolTy, lo, zero)})
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpLt, boolTy, hi, lo)})
	if e.High != nil {
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpGt, boolTy, hi, length)})
	}
	return fb.emitEval(e, ir.OpSlice, ty, str, lo, hi), nil
}

func (fb *funcBuilder) reslice(e *ast.SliceExpr, ty ir.TypeID) (ir.Operand, error) {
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
	if _, err := fb.requireSlice(e.X, args[0]); err != nil {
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
	hi := args[len(args)-1]
	if e.High == nil {
		hi = fb.emitEval(e, ir.OpLen, idxTy, sl)
	}
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpLt, boolTy, lo, zero)})
	fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpLt, boolTy, hi, lo)})
	if e.High != nil {
		capacity := fb.emitEval(e, ir.OpCap, idxTy, sl)
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapSliceBounds, Cond: fb.emitEval(e, ir.OpGt, boolTy, hi, capacity)})
	}
	return fb.emitEval(e, ir.OpSlice, ty, sl, lo, hi), nil
}

func (fb *funcBuilder) sliceArray(e *ast.SliceExpr, base types.Type, ty ir.TypeID) (ir.Operand, error) {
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
		if expr == nil {
			continue
		}
		v := fb.l.pkg.Info.Types[expr].Value
		if v == nil {
			return nil, fmt.Errorf("%s: nonconstant slice bound", fb.l.pos(expr))
		}
		bounds[i] = v
	}
	ptrTy, err := fb.l.types.lower(types.NewPointer(base))
	if err != nil {
		return nil, err
	}
	addr, err := fb.arraySliceAddr(e, ptrTy, indirect)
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

func (fb *funcBuilder) arraySliceAddr(e *ast.SliceExpr, ptrTy ir.TypeID, indirect bool) (ir.Operand, error) {
	if !indirect {
		return fb.address(e.X, ptrTy)
	}
	addr, err := fb.evalExpr(e.X)
	if err != nil {
		return nil, err
	}
	fb.nilTrap(e, addr)
	return addr, nil
}

func (fb *funcBuilder) fieldPlace(e *ast.SelectorExpr) (ir.Place, error) {
	sel := fb.l.pkg.Info.Selections[e]
	if sel == nil {
		if v, ok := fb.l.pkg.Info.Uses[e.Sel].(*types.Var); ok {
			if gid, ok := fb.l.globalIDs[v]; ok {
				return ir.Global{Global: gid}, nil
			}
		}
		return nil, fmt.Errorf("%s: unsupported field selection", fb.l.pos(e))
	}
	if sel.Kind() != types.FieldVal {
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
		if v, ok := fb.l.pkg.Info.Uses[x].(*types.Var); ok {
			if gid, ok := fb.l.globalIDs[v]; ok {
				return loweredPlace{Place: ir.Global{Global: gid}}, nil
			}
		}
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
		if _, isConst := dst.Index.(ir.Const); !isConst {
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
			var valExprs []ast.Expr
			var indices []int64
			var nextIdx int64
			for _, elt := range x.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					tv := fb.l.pkg.Info.Types[kv.Key]
					if tv.Value == nil {
						return nil, fmt.Errorf("%s: non-constant array literal index", fb.l.pos(kv.Key))
					}
					k, ok := constant.Int64Val(tv.Value)
					if !ok || k < 0 {
						return nil, fmt.Errorf("%s: invalid array literal index", fb.l.pos(kv.Key))
					}
					nextIdx = k
					elt = kv.Value
				}
				indices = append(indices, nextIdx)
				valExprs = append(valExprs, elt)
				nextIdx++
			}
			values, err := fb.orderedOperands(valExprs)
			if err != nil {
				return nil, err
			}
			idxTy := fb.l.types.int64Type()
			for i, v := range values {
				idx := ir.Const{Type: idxTy, Int: big.NewInt(indices[i])}
				p := ir.Index{Base: ir.Deref{Ptr: ir.Value{ID: dst}}, Index: idx}
				fb.emit(ir.Assign{Origin: fb.at(valExprs[i]), Dst: p, Src: v})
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
