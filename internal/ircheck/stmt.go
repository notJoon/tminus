package ircheck

import (
	"errors"
	"fmt"
	"maps"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

func checkBody(p *ir.Program, fn *ir.Func, harness bool) error {
	if fn.Labels < 0 {
		return errors.New("negative label count")
	}
	fc := &funcChecker{
		prog:    p,
		fn:      fn,
		harness: harness,
		flow:    newFlowState(len(fn.Values), fn.Labels),
	}
	if err := fc.block(fn.Body); err != nil {
		return err
	}
	if err := fc.flow.finish(fn.Name); err != nil {
		return err
	}
	// Opaque callees have signatures only.
	if len(fn.Body) == 0 && slices.ContainsFunc(p.Specs, func(s ir.Spec) bool {
		return slices.Contains(s.Opaque, fn.Name) || slices.Contains(s.OpaqueFunction, fn.Name)
	}) {
		return nil
	}
	if len(fn.Results) > 0 && fallsThrough(fn.Body) {
		return fmt.Errorf("function %s finished without returning", fn.Name)
	}
	return nil
}

// blockExit summarizes the pure control-flow exit properties of an IR block.
type blockExit struct {
	live  bool
	broke bool
	jumps map[ir.LabelID]bool
}

func mergeJumps(sets ...map[ir.LabelID]bool) map[ir.LabelID]bool {
	out := make(map[ir.LabelID]bool)
	for _, set := range sets {
		maps.Copy(out, set)
	}
	return out
}

// fallsThrough reports whether control can reach the end of body without returning
// or unconditionally panicking. Keep in sync with vcgen's falls_through.
func fallsThrough(body ir.Block) bool {
	end := evalBlockExit(body, nil)
	return end.live || len(end.jumps) > 0
}

func evalBlockExit(body ir.Block, pending map[ir.LabelID]bool) blockExit {
	flow := blockExit{live: true, jumps: mergeJumps(pending)}
	for _, stmt := range body {
		if label, ok := stmt.(ir.Label); ok {
			resumed := flow.jumps[label.Target]
			next := mergeJumps(flow.jumps)
			delete(next, label.Target)
			flow = blockExit{live: flow.live || resumed, broke: flow.broke, jumps: next}
			continue
		}
		if !flow.live {
			continue
		}
		switch s := stmt.(type) {
		case ir.Jump:
			next := mergeJumps(flow.jumps)
			next[s.Target] = true
			flow = blockExit{live: false, broke: flow.broke, jumps: next}
		case ir.Return, ir.Continue:
			flow = blockExit{live: false, broke: flow.broke, jumps: flow.jumps}
		case ir.Break:
			flow = blockExit{live: false, broke: true, jumps: flow.jumps}
		case ir.Trap:
			c, _ := s.Cond.(ir.Const)
			flow = blockExit{live: s.Kind != ir.TrapUnsupported && (s.Kind != ir.TrapPanic || !c.Bool), broke: flow.broke, jumps: flow.jumps}
		case ir.Unwind:
			inner := evalBlockExit(s.Body, flow.jumps)
			flow = blockExit{live: inner.live, broke: flow.broke || inner.broke, jumps: inner.jumps}
		case ir.If:
			yes := evalBlockExit(s.Then, nil)
			no := evalBlockExit(s.Else, nil)
			flow = blockExit{
				live:  yes.live || no.live,
				broke: flow.broke || yes.broke || no.broke,
				jumps: mergeJumps(flow.jumps, yes.jumps, no.jumps),
			}
		case ir.Loop:
			h := evalBlockExit(s.Head, nil)
			b := evalBlockExit(s.Body, h.jumps)
			p := evalBlockExit(s.Post, b.jumps)
			c, _ := s.Cond.(ir.Const)
			exits := h.broke || b.broke || p.broke
			flow = blockExit{
				live:  exits || !c.Bool,
				broke: flow.broke,
				jumps: mergeJumps(flow.jumps, p.jumps),
			}
		}
	}
	return flow
}

type incoming struct {
	defined []bool
	blocks  []int
}

// flowState tracks SSA single-definition, path-intersected value availability,
// and forward-jump lexical block boundaries within one IR function.
type flowState struct {
	seen      []bool
	defined   []bool
	labels    map[ir.LabelID]bool
	pending   map[ir.LabelID]incoming
	blocks    []int
	nextBlock int
	numLabels int
}

func newFlowState(numValues, numLabels int) flowState {
	return flowState{
		seen:      make([]bool, numValues),
		defined:   make([]bool, numValues),
		labels:    make(map[ir.LabelID]bool),
		pending:   make(map[ir.LabelID]incoming),
		numLabels: numLabels,
	}
}

func (f *flowState) enterBlock() func() {
	f.nextBlock++
	f.blocks = append(f.blocks, f.nextBlock)
	return func() { f.blocks = f.blocks[:len(f.blocks)-1] }
}

func (f *flowState) snapshot() []bool       { return slices.Clone(f.defined) }
func (f *flowState) restore(defined []bool) { f.defined = defined }

func (f *flowState) define(v ir.ValueID) error {
	if !inRange(v, len(f.seen)) {
		return fmt.Errorf("ValueID %d out of range", v)
	}
	if f.seen[v] {
		return fmt.Errorf("ValueID %d defined more than once", v)
	}
	f.seen[v] = true
	f.defined[v] = true
	return nil
}

func (f *flowState) checkDefined(v ir.ValueID) error {
	if !inRange(v, len(f.defined)) {
		return fmt.Errorf("ValueID %d out of range", v)
	}
	if !f.defined[v] {
		return fmt.Errorf("ValueID %d used before definition", v)
	}
	return nil
}

func (f *flowState) jump(target ir.LabelID) error {
	if !inRange(target, f.numLabels) || f.labels[target] {
		return fmt.Errorf("invalid forward jump to label %d", target)
	}
	edge, ok := f.pending[target]
	if !ok {
		f.pending[target] = incoming{slices.Clone(f.defined), slices.Clone(f.blocks)}
		return nil
	}
	for i := range edge.defined {
		edge.defined[i] = edge.defined[i] && f.defined[i]
	}
	for len(edge.blocks) > 0 && !slices.Contains(f.blocks, edge.blocks[len(edge.blocks)-1]) {
		edge.blocks = edge.blocks[:len(edge.blocks)-1]
	}
	f.pending[target] = edge
	return nil
}

func (f *flowState) label(target ir.LabelID) error {
	if !inRange(target, f.numLabels) || f.labels[target] {
		return fmt.Errorf("invalid label %d", target)
	}
	f.labels[target] = true
	if edge, ok := f.pending[target]; ok {
		if !slices.Contains(edge.blocks, f.blocks[len(f.blocks)-1]) {
			return fmt.Errorf("jump enters block at label %d", target)
		}
		for i := range f.defined {
			f.defined[i] = f.defined[i] && edge.defined[i]
		}
		delete(f.pending, target)
	}
	return nil
}

func (f *flowState) finish(fnName string) error {
	for id := range f.pending {
		return fmt.Errorf("func %s: missing label %d", fnName, id)
	}
	return nil
}

type funcChecker struct {
	prog      *ir.Program
	fn        *ir.Func
	harness   bool
	loopDepth int
	flow      flowState
}

func (fc *funcChecker) block(body ir.Block) error {
	defer fc.flow.enterBlock()()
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

func (fc *funcChecker) defineValue(v ir.ValueID) (ir.TypeID, error) {
	if err := fc.flow.define(v); err != nil {
		return 0, err
	}
	return fc.fn.Values[v], nil
}

func (fc *funcChecker) operandType(op ir.Operand) (ir.TypeID, error) {
	switch v := op.(type) {
	case ir.Value:
		if err := fc.flow.checkDefined(v.ID); err != nil {
			return 0, err
		}
		return fc.fn.Values[v.ID], nil
	case ir.Const:
		if !validTypeID(fc.prog, v.Type) {
			return 0, fmt.Errorf("Const TypeID %d out of range", v.Type)
		}
		base := fc.underlying(v.Type)
		_, isStr := base.(ir.StringType)
		if !isStr && v.StringHex != "" {
			return 0, errors.New("string literal on non-string Const")
		}
		switch base.(type) {
		case ir.StringType:
			if v.Int != nil || v.Bool {
				return 0, errors.New("numeric or boolean literal on string Const")
			}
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
	case ir.SliceIndex:
		ty, err := fc.operandType(p.Slice)
		if err != nil {
			return 0, err
		}
		sl, ok := fc.underlying(ty).(ir.SliceType)
		if !ok {
			return 0, errors.New("slice index requires slice")
		}
		idx, err := fc.operandType(p.Index)
		if err != nil {
			return 0, err
		}
		if _, ok := fc.underlying(idx).(ir.IntType); !ok {
			return 0, errors.New("slice index requires integer")
		}
		return sl.Elem, nil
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
	case ir.Unwind:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		before := fc.flow.snapshot()
		defer fc.flow.restore(before)
		return fc.block(s.Body)
	case ir.If:
		if err := fc.checkBoolCond("if", s.Span, s.Cond); err != nil {
			return err
		}
		before := fc.flow.snapshot()
		if err := fc.block(s.Then); err != nil {
			return err
		}
		fc.flow.restore(slices.Clone(before))
		if err := fc.block(s.Else); err != nil {
			return err
		}
		fc.flow.restore(before)
		return nil
	case ir.Jump:
		if err := fc.flow.jump(s.Target); err != nil {
			return err
		}
		return checkSpan(fc.prog, s.Span)
	case ir.Label:
		if err := fc.flow.label(s.Target); err != nil {
			return err
		}
		return checkSpan(fc.prog, s.Span)
	case ir.Loop:
		before := fc.flow.snapshot()
		if err := fc.block(s.Head); err != nil {
			return err
		}
		if err := fc.checkBoolCond("loop", s.Span, s.Cond); err != nil {
			return err
		}
		head := fc.flow.snapshot()
		fc.loopDepth++
		if err := fc.block(s.Body); err != nil {
			return err
		}
		fc.loopDepth--
		fc.flow.restore(head)
		if err := fc.block(s.Post); err != nil {
			return err
		}
		fc.flow.restore(before)
		return nil
	case ir.Break, ir.Continue:
		if fc.loopDepth == 0 {
			return fmt.Errorf("%T outside loop", s)
		}
		return nil
	case ir.AddrOf:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		switch ir.Root(s.Src).(type) {
		case ir.Local, ir.Global, ir.Deref:
		default:
			return errors.New("address requires local, global or struct field")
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
		return fc.checkEval(s)
	case ir.Call:
		return fc.checkCall(s)
	case ir.Choose:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		dstTy, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}
		return fc.checkChoice(dstTy, s.Input != "")
	case ir.Raw:
		return fc.checkRaw(s)
	case ir.Trap:
		if !s.Kind.Valid() {
			return fmt.Errorf("unknown trap kind %q", s.Kind)
		}
		if s.Kind == ir.TrapUnsupported {
			c, ok := s.Cond.(ir.Const)
			if !ok || !c.Bool || c.Int != nil || c.StringHex != "" || s.Reason == "" || s.Span == nil || s.Span.Line <= 0 || s.Span.Col <= 0 {
				return errors.New("unsupported trap requires literal true, a reason and a source position")
			}
			if err := fc.checkBoolCond("trap", s.Span, s.Cond); err != nil {
				return err
			}
			if fc.prog.Files[s.Span.File].Path == "" {
				return errors.New("unsupported trap requires a source file")
			}
			return nil
		}
		if s.Reason != "" {
			return errors.New("only unsupported traps may have a reason")
		}
		return fc.checkBoolCond("trap", s.Span, s.Cond)
	case ir.Assert:
		for _, id := range s.Locals {
			if _, err := fc.placeType(ir.Local{Local: id}); err != nil {
				return err
			}
		}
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

func (fc *funcChecker) checkEval(s ir.Eval) error {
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
		return fc.checkTypeTest(s, argTys, dstTy)
	}
	if !sameType(fc.prog, dstTy, s.Type) {
		return fmt.Errorf("eval result type %d does not match Dst type %d", s.Type, dstTy)
	}
	err = fc.checkEvalOp(s, argTys, dstTy)
	if err != nil && s.Span != nil {
		return fmt.Errorf("%s:%d:%d: %w", fc.prog.Files[s.Span.File].Path, s.Span.Line, s.Span.Col, err)
	}
	return err
}

func (fc *funcChecker) checkTypeTest(s ir.Eval, argTys []ir.TypeID, dstTy ir.TypeID) error {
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
		if !fc.isBool(dstTy) {
			return errors.New("type_is requires bool result")
		}
		return nil
	}
	if dstTy != s.Type {
		return errors.New("type_assert result mismatch")
	}
	return nil
}

func (fc *funcChecker) checkCall(s ir.Call) error {
	if id := s.Callee.Contract; id != nil {
		if (s.Callee.Kind != ir.CalleeExtern && s.Callee.Kind != ir.CalleeIface) || !inRange(*id, len(fc.prog.ContractTargets)) || fc.prog.ContractTargets[*id] != s.Callee.Name {
			return fmt.Errorf("invalid contract target %d", *id)
		}
	}
	if err := checkSpan(fc.prog, s.Span); err != nil {
		return err
	}
	switch s.Callee.Kind {
	case ir.CalleeBuiltin:
		return fc.checkBuiltinCall(s)
	case ir.CalleeExtern:
		if s.Callee.Name == "" {
			return errors.New("missing extern name")
		}
		return fc.checkCallOperands(s, nil, nil)
	case ir.CalleeIntrinsic:
		return fc.checkIntrinsic(s)
	case ir.CalleeIface:
		return fc.checkIfaceCallee(s)
	case ir.CalleeFunc:
		return fc.checkFuncCall(s)
	default:
		return fmt.Errorf("unsupported callee kind %q", s.Callee.Kind)
	}
}

func (fc *funcChecker) checkBuiltinCall(s ir.Call) error {
	switch s.Callee.Name {
	case "copy":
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
	case "make":
		if len(s.Args) < 1 || len(s.Args) > 2 || len(s.Dsts) != 1 {
			return errors.New("invalid make arity")
		}
		return fc.checkCallOperands(s, func(_ int, ty ir.TypeID) error {
			if !fc.isInt(ty) {
				return errors.New("make requires integer length")
			}
			return nil
		}, func(_ int, ty ir.TypeID) error {
			if _, ok := fc.underlying(ty).(ir.SliceType); !ok {
				return errors.New("make requires slice result")
			}
			return nil
		})
	default:
		return fmt.Errorf("unsupported builtin %q", s.Callee.Name)
	}
}

func (fc *funcChecker) checkFuncCall(s ir.Call) error {
	if !validFuncID(fc.prog, s.Callee.Func) {
		return fmt.Errorf("call FuncID %d out of range", s.Callee.Func)
	}
	target := &fc.prog.Funcs[s.Callee.Func]
	if len(s.Args) != len(target.Params) {
		return fmt.Errorf("call to %s: got %d args, want %d", target.Name, len(s.Args), len(target.Params))
	}
	if len(s.Dsts) != len(target.Results) {
		return fmt.Errorf("call to %s: got %d dsts, want %d", target.Name, len(s.Dsts), len(target.Results))
	}
	return fc.checkCallOperands(s, func(i int, argTy ir.TypeID) error {
		wantTy := target.Locals[target.Params[i]].Type
		if !sameType(fc.prog, argTy, wantTy) {
			return fmt.Errorf("call to %s arg[%d]: type %d != %d", target.Name, i, argTy, wantTy)
		}
		return nil
	}, func(i int, dstTy ir.TypeID) error {
		if !sameType(fc.prog, dstTy, target.Results[i]) {
			return fmt.Errorf("call to %s dst[%d]: type %d != %d", target.Name, i, dstTy, target.Results[i])
		}
		return nil
	})
}

func (fc *funcChecker) checkRaw(s ir.Raw) error {
	if err := checkSpan(fc.prog, s.Span); err != nil {
		return err
	}
	for i, b := range s.Binds {
		if !b.Role.Valid() {
			return fmt.Errorf("raw bind[%d]: invalid role %q", i, b.Role)
		}
		if b.Name == "" {
			return fmt.Errorf("raw bind[%d]: empty name", i)
		}
		ty, err := fc.operandType(b.Val)
		if err != nil {
			return err
		}
		if ptr, ok := fc.underlying(ty).(ir.PointerType); ok && ptr.ZeroSize && b.Referenced {
			if _, nilPtr := b.Val.(ir.Const); !nilPtr {
				return fmt.Errorf("raw binding %s: cannot observe pointers to zero-size type", b.Name)
			}
		}
	}
	_, err := fc.defineValue(s.Dst)
	return err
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
	target, err := fc.resolveDispatchTarget(iface, s.Callee.Func, len(params), len(method.Results))
	if err != nil {
		return err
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

func (fc *funcChecker) resolveDispatchTarget(iface ir.InterfaceType, fid ir.FuncID, numParams, numResults int) (*ir.Func, error) {
	if iface.Open {
		if fid != 0 {
			return nil, errors.New("unexpected dispatch function for summary")
		}
		return nil, nil
	}
	if fid == 0 || !validFuncID(fc.prog, fid) {
		return nil, errors.New("invalid interface dispatch function")
	}
	target := &fc.prog.Funcs[fid]
	if len(target.Params) != numParams || len(target.Results) != numResults {
		return nil, errors.New("dispatch arity mismatch")
	}
	return target, nil
}
