package lower

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

type declSlot struct {
	local ir.LocalID
	ty    ir.TypeID
}

type specBuilder struct {
	*funcBuilder
	spec    *frontend.VerificationSpec
	decls   map[string]declSlot
	returns map[string]bool
	binds   []ir.Bind
}

// specOrigin points a harness statement at the spec field it came from, since
// harness code has no Go source span.
func (sb *specBuilder) specOrigin(field string) ir.Origin {
	o := sb.origin(nil)
	o.Spec = &ir.SpecPath{Spec: sb.spec.ID, Field: field}
	return o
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

	sb := &specBuilder{
		funcBuilder: l.newFuncBuilder(spec.ID, nil),
		spec:        spec,
		decls:       make(map[string]declSlot, len(spec.Decls)),
		returns:     make(map[string]bool),
		// Serialize as [] rather than null, matching the golden JSON.
		binds: []ir.Bind{},
	}

	if err := sb.lowerDecls(); err != nil {
		return err
	}
	// Capped so later post_ appends never write into the precondition binds.
	sb.lowerConds("preconditions", spec.Preconditions, slices.Clip(sb.binds),
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assume{Origin: o, Cond: c} })

	for i := range spec.Steps {
		if err := sb.lowerStep(i, &spec.Steps[i]); err != nil {
			return err
		}
	}
	if err := sb.bindPostDecls(); err != nil {
		return err
	}
	sb.lowerConds("postconditions", spec.Postconditions, sb.binds,
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assert{Origin: o, Cond: c} })

	harnessID := ir.FuncID(len(l.prog.Funcs))
	l.prog.Funcs = append(l.prog.Funcs, sb.fn)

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
		Harness:     harnessID,
		Expect:      expect,
		CheckSafety: checkSafety,
		SkipInit:    spec.SkipInit,
		LoopFuel:    loopFuel,
	})
	return nil
}

func (sb *specBuilder) lowerDecls() error {
	for i := range sb.spec.Decls {
		d := &sb.spec.Decls[i]
		if d.Name == "_" {
			return fmt.Errorf("spec %s decls[%d].name: '_' is not a valid decl name", sb.spec.ID, i)
		}
		tyID, err := sb.l.lowerDeclType(sb.spec.ID, i, d)
		if err != nil {
			return err
		}
		field := fmt.Sprintf("decls[%d]", i)
		valueTy := tyID
		ptr, isPtr := sb.l.prog.Types[tyID].(ir.PointerType)
		if isPtr {
			valueTy = ptr.Elem
		}
		chosen := sb.allocValue(valueTy)
		locID := sb.addSpecLocal(d.Name, tyID)
		sb.emit(ir.Choose{Origin: sb.specOrigin(field), Dst: chosen})
		value := ir.Value{ID: chosen}
		if isPtr {
			p := sb.allocValue(tyID)
			sb.emit(
				ir.New{Origin: sb.specOrigin(field), Dst: p, Type: valueTy},
				ir.Assign{Origin: sb.specOrigin(field), Dst: ir.Deref{Ptr: ir.Value{ID: p}}, Src: value},
			)
			value = ir.Value{ID: p}
		}
		sb.emit(ir.Assign{Origin: sb.specOrigin(field), Dst: ir.Local{Local: locID}, Src: value})
		sb.decls[d.Name] = declSlot{local: locID, ty: tyID}
		if err := sb.bindValue(field, "pre_"+d.Name, tyID, value); err != nil {
			return err
		}
	}
	return nil
}

func (sb *specBuilder) lowerStep(i int, step *frontend.CallStep) error {
	if err := validateSupportedStep(sb.spec.ID, i, step); err != nil {
		return err
	}
	calleeID, ok := sb.l.funcIDs[resolveCall(sb.l.pkg, step.Call)]
	if !ok {
		return fmt.Errorf("spec %s steps[%d]: unknown function %q", sb.spec.ID, i, step.Call)
	}
	calleeFn := &sb.l.prog.Funcs[calleeID]
	if (step.Receiver != "") != (calleeFn.Recv != nil) {
		return fmt.Errorf("spec %s steps[%d]: receiver mismatch", sb.spec.ID, i)
	}
	paramOffset := 0
	if step.Receiver != "" {
		paramOffset = 1
	}
	wantArgs := len(calleeFn.Params) - paramOffset
	if len(step.Args) != wantArgs {
		return fmt.Errorf("spec %s steps[%d]: got %d args, %q expects %d",
			sb.spec.ID, i, len(step.Args), step.Call, wantArgs)
	}
	if len(step.Returns) != 0 && len(step.Returns) != len(calleeFn.Results) {
		return fmt.Errorf("spec %s steps[%d]: returns count %d does not match %q result count %d",
			sb.spec.ID, i, len(step.Returns), step.Call, len(calleeFn.Results))
	}

	field := fmt.Sprintf("steps[%d]", i)
	callArgs := make([]ir.Operand, 0, len(calleeFn.Params))
	if step.Receiver != "" {
		slot, ok := sb.decls[step.Receiver]
		if !ok {
			return fmt.Errorf("spec %s steps[%d].receiver: %q is not a declared variable",
				sb.spec.ID, i, step.Receiver)
		}
		wantTy := calleeFn.Locals[calleeFn.Params[0]].Type
		if slot.ty != wantTy {
			return fmt.Errorf("spec %s steps[%d].receiver: type mismatch for %q",
				sb.spec.ID, i, step.Receiver)
		}
		callArgs = append(callArgs, sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local}))
	}
	for aIdx, raw := range step.Args {
		wantTy := calleeFn.Locals[calleeFn.Params[paramOffset+aIdx]].Type
		op, err := sb.lowerStepArg(i, aIdx, field, raw, wantTy)
		if err != nil {
			return err
		}
		callArgs = append(callArgs, op)
	}

	dsts := make([]ir.ValueID, len(calleeFn.Results))
	for j, ty := range calleeFn.Results {
		dsts[j] = sb.allocValue(ty)
	}
	sb.emit(ir.Call{
		Origin: sb.specOrigin(field),
		Dsts:   dsts,
		Callee: ir.Callee{Kind: ir.CalleeFunc, Func: calleeID},
		Args:   callArgs,
	})

	for j, name := range step.Returns {
		if name == "" || name == "_" {
			continue
		}
		if sb.returns[name] {
			return fmt.Errorf("spec %s steps[%d]: duplicate return binding %q", sb.spec.ID, i, name)
		}
		sb.returns[name] = true
		if err := sb.bindValue(field, "post_"+name, calleeFn.Results[j], ir.Value{ID: dsts[j]}); err != nil {
			return err
		}
	}
	return nil
}

func (sb *specBuilder) lowerStepArg(stepIdx, argIdx int, field, raw string, wantTy ir.TypeID) (ir.Operand, error) {
	if slot, ok := sb.decls[raw]; ok {
		if slot.ty != wantTy {
			return nil, fmt.Errorf("spec %s steps[%d].args[%d]: type mismatch for %q",
				sb.spec.ID, stepIdx, argIdx, raw)
		}
		return sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local}), nil
	}
	n, ok := parseDecimalInt(raw)
	if !ok {
		return nil, fmt.Errorf("spec %s steps[%d].args[%d]: %q is not a declared variable or integer literal",
			sb.spec.ID, stepIdx, argIdx, raw)
	}
	intTy, ok := sb.l.baseType(wantTy).(ir.IntType)
	if !ok {
		return nil, fmt.Errorf("spec %s steps[%d].args[%d]: integer literal %q requires integer parameter",
			sb.spec.ID, stepIdx, argIdx, raw)
	}
	if !intInRange(n, intTy) {
		kind := "unsigned"
		if intTy.Signed {
			kind = "signed"
		}
		return nil, fmt.Errorf("spec %s steps[%d].args[%d]: integer literal %q out of %d-bit %s range",
			sb.spec.ID, stepIdx, argIdx, raw, intTy.Bits, kind)
	}
	return ir.Const{Type: wantTy, Int: n}, nil
}

func parseDecimalInt(s string) (*big.Int, bool) {
	digits := strings.TrimPrefix(s, "-")
	if digits == "" {
		return nil, false
	}
	for i := range len(digits) {
		if digits[i] < '0' || digits[i] > '9' {
			return nil, false
		}
	}
	return new(big.Int).SetString(s, 10)
}

func intInRange(n *big.Int, ty ir.IntType) bool {
	if !ty.Signed {
		return n.Sign() >= 0 && n.BitLen() <= ty.Bits
	}
	half := new(big.Int).Lsh(big.NewInt(1), uint(ty.Bits-1))
	return n.Cmp(half) < 0 && n.Cmp(new(big.Int).Neg(half)) >= 0
}

func (sb *specBuilder) bindPostDecls() error {
	for i, d := range sb.spec.Decls {
		slot := sb.decls[d.Name]
		prefix := "post_" + d.Name
		// Preserve scalar harnesses when the postcondition only names step results.
		if _, ok := sb.l.prog.Types[slot.ty].(ir.PointerType); !ok &&
			(sb.returns[d.Name] || !slices.ContainsFunc(sb.spec.Postconditions, func(text string) bool { return strings.Contains(text, prefix) })) {
			continue
		}
		field := fmt.Sprintf("decls[%d]", i)
		val := sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local})
		if err := sb.bindValue(field, prefix, slot.ty, val); err != nil {
			return err
		}
	}
	return nil
}

// lowerConds lowers raw spec conditions to Raw followed by the statement wrap builds.
func (sb *specBuilder) lowerConds(kind string, conds []string, binds []ir.Bind, wrap func(ir.Origin, ir.Operand) ir.Stmt) {
	boolTy := sb.l.intern(ir.BoolType{})
	for j, text := range conds {
		field := fmt.Sprintf("%s[%d]", kind, j)
		dst := sb.allocValue(boolTy)
		raw := ir.Raw{Origin: sb.specOrigin(field), Dst: dst, Text: text, Binds: binds}
		sb.emit(raw, wrap(sb.specOrigin(field), ir.Value{ID: dst}))
	}
}

func (sb *specBuilder) bindValue(field, name string, ty ir.TypeID, v ir.Value) error {
	ptr, ok := sb.l.prog.Types[ty].(ir.PointerType)
	if !ok {
		sb.binds = append(sb.binds, ir.Bind{Name: name, Val: v})
		return nil
	}
	arr, ok := sb.l.baseType(ptr.Elem).(ir.ArrayType)
	if !ok {
		return fmt.Errorf("spec %s %s: unsupported pointer binding", sb.spec.ID, field)
	}
	elems := sb.loadAt(sb.specOrigin(field), ptr.Elem, ir.Deref{Ptr: v})
	intTy := sb.l.intern(ir.IntType{Bits: 64, Signed: true})
	sb.binds = append(sb.binds,
		ir.Bind{Name: name + "_ptr", Val: v},
		ir.Bind{Name: name + "_elems_arr", Val: elems},
		ir.Bind{Name: name + "_elems_len", Val: ir.Const{Type: intTy, Int: big.NewInt(arr.Len)}},
	)
	return nil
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
