package ircheck

import (
	"errors"
	"fmt"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

func checkBody(p *ir.Program, fn *ir.Func, harness bool) error {
	if fn.Labels < 0 {
		return errors.New("negative label count")
	}
	fc := &funcChecker{
		prog: p, fn: fn, harness: harness,
		defined: make([]bool, len(fn.Values)),
		seen:    make([]bool, len(fn.Values)),
		labels:  make(map[ir.LabelID]bool),
		pending: make(map[ir.LabelID]incoming),
	}
	if err := fc.block(fn.Body); err != nil {
		return err
	}
	for id := range fc.pending {
		return fmt.Errorf("func %s: missing label %d", fn.Name, id)
	}
	return nil
}

type incoming struct {
	defined []bool
	blocks  []int
}

func (fc *funcChecker) block(body ir.Block) error {
	fc.nextBlock++
	fc.blocks = append(fc.blocks, fc.nextBlock)
	defer func() { fc.blocks = fc.blocks[:len(fc.blocks)-1] }()
	for i, stmt := range body {
		if stmt == nil {
			return fmt.Errorf("func %s body[%d]: nil statement", fc.fn.Name, i)
		}

		switch stmt.(type) {
		case ir.Assume, ir.Assert, ir.Raw:
			if !fc.harness {
				return fmt.Errorf("func %s body[%d]: %T outside harness", fc.fn.Name, i, stmt)
			}
		}

		if err := fc.checkStmt(stmt); err != nil {
			return fmt.Errorf("func %s body[%d]: %w", fc.fn.Name, i, err)
		}
	}

	return nil
}

type funcChecker struct {
	prog      *ir.Program
	fn        *ir.Func
	harness   bool
	seen      []bool
	labels    map[ir.LabelID]bool
	pending   map[ir.LabelID]incoming
	blocks    []int
	nextBlock int
	loopDepth int
	defined   []bool // Available on every incoming path.
}

func (fc *funcChecker) defineValue(v ir.ValueID) (ir.TypeID, error) {
	if !inRange(v, len(fc.fn.Values)) {
		return 0, fmt.Errorf("ValueID %d out of range", v)
	}

	if fc.seen[v] {
		return 0, fmt.Errorf("ValueID %d defined more than once", v)
	}

	fc.seen[v] = true
	fc.defined[v] = true
	return fc.fn.Values[v], nil
}

func (fc *funcChecker) operandType(op ir.Operand) (ir.TypeID, error) {
	switch v := op.(type) {
	case ir.Value:
		if !inRange(v.ID, len(fc.fn.Values)) {
			return 0, fmt.Errorf("ValueID %d out of range", v.ID)
		}
		if !fc.defined[v.ID] {
			return 0, fmt.Errorf("ValueID %d used before definition", v.ID)
		}
		return fc.fn.Values[v.ID], nil
	case ir.Const:
		if !validTypeID(fc.prog, v.Type) {
			return 0, fmt.Errorf("Const TypeID %d out of range", v.Type)
		}
		base := fc.underlying(v.Type)
		if _, str := base.(ir.StringType); str {
			if v.Int != nil || v.Bool {
				return 0, errors.New("numeric or boolean literal on string Const")
			}
		} else if v.StringHex != "" {
			return 0, errors.New("string literal on non-string Const")
		}
		switch base.(type) {
		case ir.IntType:
			if v.Bool {
				return 0, errors.New("bool literal on int Const")
			}
		case ir.BoolType:
			if v.Int != nil {
				return 0, errors.New("int literal on bool Const")
			}
		}
		return v.Type, nil
	default:
		return 0, fmt.Errorf("unsupported operand %T", op)
	}
}

func (fc *funcChecker) placeType(pl ir.Place) (ir.TypeID, error) {
	switch p := pl.(type) {
	case ir.Local:
		if !inRange(p.Local, len(fc.fn.Locals)) {
			return 0, fmt.Errorf("LocalID %d out of range", p.Local)
		}
		return fc.fn.Locals[p.Local].Type, nil
	case ir.Deref:
		ty, err := fc.operandType(p.Ptr)
		if err != nil {
			return 0, err
		}
		ptr, ok := fc.prog.Types[ty].(ir.PointerType)
		if !ok {
			return 0, errors.New("deref requires pointer")
		}
		return ptr.Elem, nil
	case ir.FieldOf:
		ty, err := fc.placeType(p.Base)
		if err != nil {
			return 0, err
		}
		base, ok := fc.underlying(ty).(ir.StructType)
		if !ok || !inRange(p.Field, len(base.Fields)) {
			return 0, errors.New("invalid struct field")
		}
		return base.Fields[p.Field].Type, nil
	case ir.Index:
		ty, err := fc.placeType(p.Base)
		if err != nil {
			return 0, err
		}
		arr, ok := fc.underlying(ty).(ir.ArrayType)
		if !ok {
			return 0, errors.New("index requires array")
		}
		index, err := fc.operandType(p.Index)
		if err != nil {
			return 0, err
		}
		if _, ok := fc.underlying(index).(ir.IntType); !ok {
			return 0, errors.New("index requires integer")
		}
		return arr.Elem, nil
	case ir.Global:
		if !inRange(p.Global, len(fc.prog.Globals)) {
			return 0, fmt.Errorf("GlobalID %d out of range", p.Global)
		}
		return fc.prog.Globals[p.Global].Type, nil
	default:
		return 0, fmt.Errorf("unsupported place %T", pl)
	}
}

func (fc *funcChecker) underlying(id ir.TypeID) ir.Type {
	return fc.prog.Types[fc.prog.Underlying(id)]
}

func (fc *funcChecker) checkStmt(stmt ir.Stmt) error {
	switch s := stmt.(type) {
	case ir.If:
		if err := fc.checkBoolCond("if", s.Span, s.Cond); err != nil {
			return err
		}
		before := slices.Clone(fc.defined)
		if err := fc.block(s.Then); err != nil {
			return err
		}
		fc.defined = slices.Clone(before)
		if err := fc.block(s.Else); err != nil {
			return err
		}
		fc.defined = before
		return nil
	case ir.Jump:
		if !inRange(s.Target, fc.fn.Labels) || fc.labels[s.Target] {
			return fmt.Errorf("invalid forward jump to label %d", s.Target)
		}
		edge, ok := fc.pending[s.Target]
		if !ok {
			edge = incoming{slices.Clone(fc.defined), slices.Clone(fc.blocks)}
		} else {
			for i := range edge.defined {
				edge.defined[i] = edge.defined[i] && fc.defined[i]
			}
			for len(edge.blocks) > 0 && !slices.Contains(fc.blocks, edge.blocks[len(edge.blocks)-1]) {
				edge.blocks = edge.blocks[:len(edge.blocks)-1]
			}
		}
		fc.pending[s.Target] = edge
		return checkSpan(fc.prog, s.Span)
	case ir.Label:
		if !inRange(s.Target, fc.fn.Labels) || fc.labels[s.Target] {
			return fmt.Errorf("invalid label %d", s.Target)
		}
		fc.labels[s.Target] = true
		if edge, ok := fc.pending[s.Target]; ok {
			if !slices.Contains(edge.blocks, fc.blocks[len(fc.blocks)-1]) {
				return fmt.Errorf("jump enters block at label %d", s.Target)
			}
			for i := range fc.defined {
				fc.defined[i] = fc.defined[i] && edge.defined[i]
			}
			delete(fc.pending, s.Target)
		}
		return checkSpan(fc.prog, s.Span)
	case ir.Loop:
		before := slices.Clone(fc.defined)
		if err := fc.block(s.Head); err != nil {
			return err
		}
		if err := fc.checkBoolCond("loop", s.Span, s.Cond); err != nil {
			return err
		}
		head := slices.Clone(fc.defined)
		fc.loopDepth++
		if err := fc.block(s.Body); err != nil {
			return err
		}
		fc.loopDepth--
		fc.defined = head
		if err := fc.block(s.Post); err != nil {
			return err
		}
		fc.defined = before
		return nil
	case ir.Break, ir.Continue:
		if fc.loopDepth > 0 {
			return nil
		}
		return fmt.Errorf("%T outside loop", s)
	case ir.AddrOf:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		switch ir.Root(s.Src).(type) {
		case ir.Local, ir.Deref:
		default:
			return errors.New("address requires local or struct field")
		}

		ty, err := fc.placeType(s.Src)
		if err != nil {
			return err
		}
		dst, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}
		ptr, ok := fc.prog.Types[dst].(ir.PointerType)
		if !ok || ptr.Elem != ty {
			return errors.New("address type mismatch")
		}
		return nil
	case ir.New:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		dst, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}
		ptr, ok := fc.prog.Types[dst].(ir.PointerType)
		if !ok || ptr.Elem != s.Type {
			return errors.New("new destination type mismatch")
		}
		return nil
	case ir.Assign:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}

		dstTy, err := fc.placeType(s.Dst)
		if err != nil {
			return err
		}

		srcTy, err := fc.operandType(s.Src)
		if err != nil {
			return err
		}

		if !sameType(fc.prog, dstTy, srcTy) {
			return fmt.Errorf("assign type mismatch: dst=%d src=%d", dstTy, srcTy)
		}
		return nil

	case ir.Load:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}

		srcTy, err := fc.placeType(s.Src)
		if err != nil {
			return err
		}

		dstTy, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}

		if !sameType(fc.prog, dstTy, srcTy) {
			return fmt.Errorf("load type mismatch: dst=%d src=%d", dstTy, srcTy)
		}
		return nil

	case ir.Eval:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}

		if !validTypeID(fc.prog, s.Type) {
			return fmt.Errorf("eval TypeID %d out of range", s.Type)
		}

		argTys := make([]ir.TypeID, len(s.Args))
		for i, arg := range s.Args {
			ty, err := fc.operandType(arg)
			if err != nil {
				return err
			}
			argTys[i] = ty
		}

		dstTy, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}

		if s.Op == ir.OpTypeIs || s.Op == ir.OpTypeAssert {
			if len(argTys) != 1 {
				return errors.New("type test expects one interface")
			}
			iface, ok := fc.underlying(argTys[0]).(ir.InterfaceType)
			if !ok {
				return errors.New("type test expects interface")
			}
			if !iface.Open && !slices.Contains(iface.Implementors, s.Type) {
				return fmt.Errorf("%s: type %d outside implementors of interface %d", s.Op, s.Type, argTys[0])
			}
			if s.Op == ir.OpTypeIs {
				if _, ok := fc.underlying(dstTy).(ir.BoolType); !ok {
					return errors.New("type_is requires bool result")
				}
				return nil
			}
			if dstTy != s.Type {
				return errors.New("type_assert result mismatch")
			}
			return nil
		}
		if !sameType(fc.prog, dstTy, s.Type) {
			return fmt.Errorf("eval result type %d does not match Dst type %d", s.Type, dstTy)
		}
		return fc.checkEvalOp(s.Op, argTys, dstTy)

	case ir.Call:
		if id := s.Callee.Contract; id != nil {
			if (s.Callee.Kind != ir.CalleeExtern && s.Callee.Kind != ir.CalleeIface) || !inRange(*id, len(fc.prog.ContractTargets)) || fc.prog.ContractTargets[*id] != s.Callee.Name {
				return fmt.Errorf("invalid contract target %d", *id)
			}
		}
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}

		if s.Callee.Kind == ir.CalleeBuiltin && s.Callee.Name == "copy" {
			if len(s.Args) != 2 || len(s.Dsts) != 1 {
				return errors.New("invalid copy arity")
			}
			var elem ir.TypeID
			return fc.checkCallOperands(s, func(i int, ty ir.TypeID) error {
				sl, ok := fc.underlying(ty).(ir.SliceType)
				if !ok || i > 0 && !sameType(fc.prog, elem, sl.Elem) {
					return errors.New("copy requires matching slices")
				}
				elem = sl.Elem
				return nil
			}, func(_ int, ty ir.TypeID) error {
				if fc.underlying(ty) != (ir.IntType{Bits: 64, Signed: true}) {
					return errors.New("copy requires int result")
				}
				return nil
			})
		}
		if s.Callee.Kind == ir.CalleeExtern {
			if s.Callee.Name == "" {
				return errors.New("missing extern name")
			}
			return fc.checkCallOperands(s, nil, nil)
		}
		if s.Callee.Kind == ir.CalleeIntrinsic {
			return fc.checkIntrinsic(s)
		}
		if s.Callee.Kind == ir.CalleeIface {
			return fc.checkIfaceCallee(s)
		}
		if s.Callee.Kind != ir.CalleeFunc {
			return fmt.Errorf("unsupported callee kind %q", s.Callee.Kind)
		}

		if !validFuncID(fc.prog, s.Callee.Func) {
			return fmt.Errorf("call FuncID %d out of range", s.Callee.Func)
		}

		target := &fc.prog.Funcs[s.Callee.Func]
		if len(s.Args) != len(target.Params) {
			return fmt.Errorf("call to %s: got %d args, want %d", target.Name, len(s.Args), len(target.Params))
		}

		for i, arg := range s.Args {
			argTy, err := fc.operandType(arg)
			if err != nil {
				return err
			}
			// Safe to index: checkSignature validated every callee's Params first.
			wantTy := target.Locals[target.Params[i]].Type
			if !sameType(fc.prog, argTy, wantTy) {
				return fmt.Errorf("call to %s arg[%d]: type %d != %d", target.Name, i, argTy, wantTy)
			}
		}

		if len(s.Dsts) != len(target.Results) {
			return fmt.Errorf("call to %s: got %d dsts, want %d", target.Name, len(s.Dsts), len(target.Results))
		}

		for i, dst := range s.Dsts {
			dstTy, err := fc.defineValue(dst)
			if err != nil {
				return err
			}
			if !sameType(fc.prog, dstTy, target.Results[i]) {
				return fmt.Errorf("call to %s dst[%d]: type %d != %d", target.Name, i, dstTy, target.Results[i])
			}
		}
		return nil

	case ir.Choose:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		dstTy, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}
		base := fc.underlying(dstTy)
		_, boolean := base.(ir.BoolType)
		if !fc.harness && !boolean {
			return errors.New("only evaluation order choices allowed outside harness")
		}
		_, array := base.(ir.ArrayType)
		_, integer := base.(ir.IntType)
		_, str := base.(ir.StringType)
		opaque := base == (ir.ExternalType{Name: "func"})
		_, structure := base.(ir.StructType)
		_, iface := base.(ir.InterfaceType)
		if !iface && !array && !integer && !boolean && !str && !opaque && !structure {
			return fmt.Errorf("unsupported choose destination TypeID %d", dstTy)
		}
		if s.MaxCap != 0 {
			return fmt.Errorf("choose max_cap %d is only valid for slices", s.MaxCap)
		}
		return nil

	case ir.Raw:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		for i, b := range s.Binds {
			switch b.Role {
			case ir.BindPre, ir.BindPost, ir.BindSnapshot, ir.BindPreObserve, ir.BindObserve, ir.BindLiteral:
			default:
				return fmt.Errorf("raw bind[%d]: invalid role %q", i, b.Role)
			}
			if b.Name == "" {
				return fmt.Errorf("raw bind[%d]: empty name", i)
			}
			if _, err := fc.operandType(b.Val); err != nil {
				return err
			}
		}

		_, err := fc.defineValue(s.Dst)
		return err

	case ir.Trap:
		if !validTrapKind(s.Kind) {
			return fmt.Errorf("unknown trap kind %q", s.Kind)
		}
		return fc.checkBoolCond("trap", s.Span, s.Cond)

	case ir.Assert:
		return fc.checkBoolCond("assert", s.Span, s.Cond)

	case ir.Assume:
		return fc.checkBoolCond("assume", s.Span, s.Cond)

	case ir.Return:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}

		if len(s.Vals) != len(fc.fn.Results) {
			return fmt.Errorf("return has %d values, want %d", len(s.Vals), len(fc.fn.Results))
		}

		for i, val := range s.Vals {
			valTy, err := fc.operandType(val)
			if err != nil {
				return err
			}
			if !sameType(fc.prog, valTy, fc.fn.Results[i]) {
				return fmt.Errorf("return[%d] type %d != %d", i, valTy, fc.fn.Results[i])
			}
		}
		return nil

	default:
		return fmt.Errorf("unsupported statement %T", stmt)
	}
}

func (fc *funcChecker) checkBoolCond(what string, sp *ir.Span, cond ir.Operand) error {
	if err := checkSpan(fc.prog, sp); err != nil {
		return err
	}

	condTy, err := fc.operandType(cond)
	if err != nil {
		return err
	}

	if _, ok := fc.underlying(condTy).(ir.BoolType); !ok {
		return fmt.Errorf("%s condition must be bool, got TypeID %d", what, condTy)
	}

	return nil
}

func validTrapKind(k ir.TrapKind) bool {
	switch k {
	case ir.TrapBounds,
		ir.TrapSliceBounds,
		ir.TrapNilDeref,
		ir.TrapNilMapWrite,
		ir.TrapDivZero,
		ir.TrapDiv64Overflow,
		ir.TrapBitsCarry,
		ir.TrapNegativeShift,
		ir.TrapTypeAssert,
		ir.TrapMakeBounds,
		ir.TrapPanic:
		return true
	default:
		return false
	}
}

func (fc *funcChecker) checkIfaceCallee(s ir.Call) error {
	if !validTypeID(fc.prog, s.Callee.Iface) || len(s.Args) == 0 {
		return errors.New("invalid interface receiver")
	}
	iface, ok := fc.underlying(s.Callee.Iface).(ir.InterfaceType)
	if !ok {
		return errors.New("expected interface receiver")
	}
	index := s.Callee.Method
	if index == nil {
		return errors.New("missing interface method")
	}
	i := slices.IndexFunc(iface.Methods, func(m ir.IfaceMethod) bool { return m.Index == *index })
	if i < 0 {
		return errors.New("unknown interface method")
	}
	method := iface.Methods[i]

	params := append([]ir.TypeID{s.Callee.Iface}, method.Params...)
	if len(s.Args) != len(params) || len(s.Dsts) != len(method.Results) {
		return errors.New("interface method arity")
	}
	var target *ir.Func
	if iface.Open {
		if s.Callee.Func != 0 {
			return errors.New("unexpected dispatch function for summary")
		}
	} else {
		if s.Callee.Func == 0 || !validFuncID(fc.prog, s.Callee.Func) {
			return errors.New("invalid interface dispatch function")
		}
		target = &fc.prog.Funcs[s.Callee.Func]
		if len(target.Params) != len(params) || len(target.Results) != len(method.Results) {
			return errors.New("dispatch arity mismatch")
		}

	}
	return fc.checkCallOperands(s, func(i int, t ir.TypeID) error {
		if !sameType(fc.prog, t, params[i]) || target != nil && !sameType(fc.prog, t, target.Locals[target.Params[i]].Type) {
			return errors.New("interface parameter mismatch")
		}
		return nil
	}, func(i int, t ir.TypeID) error {
		if !sameType(fc.prog, t, method.Results[i]) || target != nil && !sameType(fc.prog, t, target.Results[i]) {
			return errors.New("interface result mismatch")
		}
		return nil
	})
}
