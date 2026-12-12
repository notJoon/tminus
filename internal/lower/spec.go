package lower

import (
	"encoding/hex"
	"fmt"
	"go/types"
	"maps"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

func selectPredicates(spec *frontend.VerificationSpec) (specSelection, error) {
	selected := specSelection{
		paths:       map[string]resolvedPath{},
		symbols:     map[string]bool{},
		postSymbols: map[string]bool{},
		contracts:   map[string][]*frontend.Predicate{},
	}
	parse := func(texts []string) ([]*frontend.Predicate, error) {
		var out []*frontend.Predicate
		for _, text := range texts {
			pred, err := spec.Predicate(text)
			if err != nil {
				return nil, fmt.Errorf("spec %s: %w", spec.ID, err)
			}
			out = append(out, pred)
		}
		return out, nil
	}
	var err error
	selected.pre, err = parse(spec.Preconditions)
	if err != nil {
		return specSelection{}, err
	}
	posts := spec.Postconditions
	if spec.Outcome == "panics" {
		posts = append(slices.Clip(posts), "post_panicked")
	}
	selected.post, err = parse(posts)
	if err != nil {
		return specSelection{}, err
	}
	for _, p := range selected.post {
		maps.Copy(selected.postSymbols, p.Symbols)
	}
	maps.Copy(selected.symbols, selected.postSymbols)
	for _, p := range selected.pre {
		maps.Copy(selected.symbols, p.Symbols)
	}
	for name, texts := range spec.Contracts {
		selected.contracts[name], err = parse(texts)
		if err != nil {
			return specSelection{}, err
		}
	}
	return selected, nil
}

type declSlot struct {
	local ir.LocalID
	ty    ir.TypeID
}

type specBuilder struct {
	*funcBuilder
	specSelection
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

func (l *lowerer) lowerSpec(spec *frontend.VerificationSpec, suiteDefs []string, selected specSelection) error {
	if len(spec.FuncLoopUnroll) > 0 {
		return fmt.Errorf("spec %s: func_loop_unroll is not supported yet", spec.ID)
	}
	if len(spec.Postconditions) == 0 && spec.Outcome != "panics" {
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
		specSelection: selected,
		funcBuilder:   l.newFuncBuilder(spec.ID, nil),
		spec:          spec,
		decls:         make(map[string]declSlot, len(spec.Decls)),
		returns:       make(map[string]bool),
		// Serialize as [] rather than null, matching the golden JSON.
		binds: []ir.Bind{},
	}

	if err := sb.initDecls(); err != nil {
		return err
	}
	// Capped so later post_ appends never write into the precondition binds.
	sb.lowerConds("preconditions", selected.pre, slices.Clip(sb.binds),
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assume{Origin: o, Cond: c} })

	for i := range spec.Steps {
		if err := sb.lowerStep(i, &spec.Steps[i]); err != nil {
			return err
		}
		if label := spec.Steps[i].Snapshot; label != "" {
			if err := sb.snapshot(label, selected.postSymbols); err != nil {
				return err
			}
		}
	}
	if err := sb.snapshot("post", selected.postSymbols); err != nil {
		return err
	}

	if selected.postSymbols["post_panicked"] {
		ty := l.intern(ir.BoolType{})
		dst := sb.allocValue(ty)
		sb.emit(ir.Eval{Origin: sb.specOrigin("outcome"), Op: ir.OpPanicked, Dst: dst, Type: ty, Args: []ir.Operand{}})
		sb.binds = append(sb.binds, ir.Bind{Role: ir.BindPost, Name: "post_panicked", Val: ir.Value{ID: dst}})
	}
	names := make(map[string]bool)
	for _, b := range sb.binds {
		if names[b.Name] {
			return fmt.Errorf("spec %s: duplicate snapshot symbol %q", spec.ID, b.Name)
		}
		names[b.Name] = true
	}
	sb.lowerConds("postconditions", selected.post, sb.binds,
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
	contracts := make(map[string][]ir.Predicate)
	for name, predicates := range selected.contracts {
		contracts[name] = make([]ir.Predicate, len(predicates))
		for i, p := range predicates {
			contracts[name][i] = ir.Predicate{Text: p.Text, Symbols: slices.Sorted(maps.Keys(p.Symbols))}
		}
	}
	l.prog.Specs = append(l.prog.Specs, ir.Spec{
		OpaqueFunction: spec.OpaqueFunction, Opaque: spec.Opaque, Contracts: contracts, RecursionDepth: spec.RecursionDepth,
		AllowPanic:  spec.Outcome == "panics" || spec.Outcome == "any",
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

func (sb *specBuilder) initDecl(field, name string, tyID ir.TypeID) ir.Value {
	valueTy := tyID
	ptr, isPtr := sb.l.prog.Types[tyID].(ir.PointerType)
	if isPtr {
		valueTy = ptr.Elem
	}
	chosen := sb.allocValue(valueTy)
	locID := sb.addSpecLocal(name, tyID)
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
	sb.emit(ir.Assign{DeclInit: true, Origin: sb.specOrigin(field), Dst: ir.Local{Local: locID}, Src: value})
	sb.decls[name] = declSlot{local: locID, ty: tyID}
	return value
}

func (sb *specBuilder) lowerStep(i int, step *frontend.CallStep) error {
	if err := validateSupportedStep(sb.spec.ID, i, step); err != nil {
		return err
	}
	if step.SetField != "" {
		field := fmt.Sprintf("steps[%d].set_field", i)
		p, err := sb.fieldPath(field, step.SetField, true)
		if err != nil {
			return fmt.Errorf("spec %s %s: %w", sb.spec.ID, field, err)
		}
		v, err := sb.stepOperand(field, field, step.FieldValue, p.ty)
		if err != nil {
			return err
		}
		sb.emit(ir.Assign{Origin: sb.specOrigin(field), Dst: p.place, Src: v})
		return nil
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
		op, err := sb.stepOperand(field, fmt.Sprintf("%s.args[%d]", field, aIdx), raw, wantTy)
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
		if err := sb.bindValue(ir.BindPost, field, "post_"+name, calleeFn.Results[j], ir.Value{ID: dsts[j]}); err != nil {
			return err
		}
	}
	return nil
}

func (sb *specBuilder) stepOperand(field, source, raw string, wantTy ir.TypeID) (ir.Operand, error) {
	if slot, ok := sb.decls[raw]; ok {
		arg := sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local})
		target := sb.l.goTypes[wantTy]
		if slot.ty == wantTy || target != nil && types.AssignableTo(sb.l.goTypes[slot.ty], target) {
			v, err := sb.coerceGo(func() ir.Origin { return sb.specOrigin(field) }, arg, target)
			if err == nil && sb.operandType(v) == wantTy {
				return v, nil
			}
		}
		return nil, fmt.Errorf("spec %s %s: type mismatch for %q", sb.spec.ID, source, raw)
	}
	if raw == "nil" {
		switch sb.l.baseType(wantTy).(type) {
		case ir.InterfaceType, ir.ExternalType:
			return ir.Const{Type: wantTy}, nil
		}
	}
	if _, ok := sb.l.baseType(wantTy).(ir.StringType); ok && strings.HasPrefix(raw, `"`) {
		s, err := strconv.Unquote(raw)
		if err != nil {
			return nil, fmt.Errorf("spec %s %s: %w", sb.spec.ID, source, err)
		}
		return ir.Const{Type: wantTy, StringHex: hex.EncodeToString([]byte(s))}, nil
	}
	n, ok := parseDecimalInt(raw)
	if !ok {
		return nil, fmt.Errorf("spec %s %s: %q is not a declared variable or a supported literal",
			sb.spec.ID, source, raw)
	}
	intTy, ok := sb.l.baseType(wantTy).(ir.IntType)
	if !ok {
		return nil, fmt.Errorf("spec %s %s: integer literal %q requires integer parameter",
			sb.spec.ID, source, raw)
	}
	if !intInRange(n, intTy) {
		kind := "unsigned"
		if intTy.Signed {
			kind = "signed"
		}
		return nil, fmt.Errorf("spec %s %s: integer literal %q out of %d-bit %s range",
			sb.spec.ID, source, raw, intTy.Bits, kind)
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

func (sb *specBuilder) bindObserved(label string) error {
	role := ir.BindObserve
	if label == "pre" {
		role = ir.BindPreObserve
	}
	for i, path := range sb.spec.Observe {
		field := fmt.Sprintf("observe[%d]", i)
		p, err := sb.fieldPath(field, path, false)
		if err != nil {
			return fmt.Errorf("spec %s %s: %w", sb.spec.ID, field, err)
		}
		switch sb.l.baseType(p.ty).(type) {
		case ir.IntType, ir.BoolType, ir.StringType, ir.ExternalType, ir.PointerType, ir.ArrayType, ir.InterfaceType:
		default:
			return fmt.Errorf("spec %s %s: unsupported observed field type", sb.spec.ID, field)
		}
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: label + "_" + p.name, Val: sb.loadAt(sb.specOrigin(field), p.ty, p.place)})
	}
	return nil
}

func (sb *specBuilder) initDecls() error {
	for i, d := range sb.spec.Decls {
		if d.Name == "_" {
			return fmt.Errorf("spec %s decls[%d].name: '_' is not a valid decl name", sb.spec.ID, i)
		}
		ty, err := sb.l.lowerDeclType(sb.spec.ID, i, &d)
		if err != nil {
			return err
		}
		field := fmt.Sprintf("decls[%d]", i)
		val := sb.initDecl(field, d.Name, ty)
		if err := sb.bindValue(ir.BindPre, field, "pre_"+d.Name, ty, val); err != nil {
			return err
		}
	}
	return sb.bindObserved("pre")
}

func (sb *specBuilder) snapshot(label string, postSymbols map[string]bool) error {
	for i, d := range sb.spec.Decls {
		field := fmt.Sprintf("decls[%d]", i)
		name := label + "_" + d.Name
		slot := sb.decls[d.Name]
		// Keep legacy harnesses compact when only step results are referenced.
		if _, ptr := sb.l.prog.Types[slot.ty].(ir.PointerType); label == "post" && !ptr && (sb.returns[d.Name] || !postSymbols[name]) {
			continue
		}
		val := sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local})
		role := ir.BindSnapshot
		if label == "post" {
			role = ir.BindPost
		}
		if err := sb.bindValue(role, field, name, sb.decls[d.Name].ty, val); err != nil {
			return err
		}
	}
	return sb.bindObserved(label)
}

func (sb *specBuilder) lowerConds(kind string, conds []*frontend.Predicate, binds []ir.Bind, wrap func(ir.Origin, ir.Operand) ir.Stmt) {
	boolTy := sb.l.intern(ir.BoolType{})
	for j, p := range conds {
		field := fmt.Sprintf("%s[%d]", kind, j)
		dst := sb.allocValue(boolTy)
		local := slices.Clone(binds)
		for i := range local {
			local[i].Referenced = p.Symbols[local[i].Name]
		}
		var text strings.Builder
		start := 0
		seen := map[string]bool{}
		for _, span := range p.Literals {
			literal := hex.EncodeToString([]byte(span.Value))
			name := "$str_" + literal
			for sb.symbols[name] {
				name += "$"
			}
			if !seen[name] {
				local = append(local, ir.Bind{Name: name, Role: ir.BindLiteral, Referenced: true, Val: ir.Const{Type: sb.l.intern(ir.StringType{}), StringHex: literal}})
				seen[name] = true
			}
			text.WriteString(p.Text[start:span.Start])
			text.WriteString(" " + name + " ")
			start = span.End
		}
		text.WriteString(p.Text[start:])
		sb.emit(ir.Raw{Origin: sb.specOrigin(field), Dst: dst, Text: text.String(), Binds: local}, wrap(sb.specOrigin(field), ir.Value{ID: dst}))
	}
}

func (sb *specBuilder) bindValue(role ir.BindRole, field, name string, ty ir.TypeID, v ir.Value) error {
	if _, aggregate := sb.l.baseType(ty).(ir.StructType); aggregate && !sb.symbols[name] {
		return nil
	}
	ptr, ok := sb.l.prog.Types[ty].(ir.PointerType)
	if !ok {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
		return nil
	}
	arr, ok := sb.l.baseType(ptr.Elem).(ir.ArrayType)
	if !ok {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
		return nil
	}
	// Older pointer-to-array specs use only the suffixed bindings.
	if sb.symbols[name] {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
	}
	elems := sb.loadAt(sb.specOrigin(field), ptr.Elem, ir.Deref{Ptr: v})
	intTy := sb.int64Type()
	sb.binds = append(sb.binds,
		ir.Bind{Role: role, Name: name + "_ptr", Val: v},
		ir.Bind{Role: role, Name: name + "_elems_arr", Val: elems},
		ir.Bind{Role: role, Name: name + "_elems_len", Val: ir.Const{Type: intTy, Int: big.NewInt(arr.Len)}},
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
	}
	if st.SetField != "" || st.FieldValue != "" {
		switch {
		case st.SetField == "":
			return fmt.Errorf("spec %s steps[%d]: field_value requires set_field", specID, idx)
		case st.FieldValue == "":
			return fmt.Errorf("spec %s steps[%d]: set_field requires field_value", specID, idx)
		case st.Call != "" || st.Receiver != "" || len(st.Args)+len(st.Returns) > 0:
			return fmt.Errorf("spec %s steps[%d]: set_field cannot include call operands", specID, idx)
		}
	}
	switch {
	case st.SlotIndex != "" || st.SlotValue != "":
		return fmt.Errorf("spec %s steps[%d]: slot_index/slot_value is not supported yet", specID, idx)
	case st.Call == "" && st.SetField == "":
		return fmt.Errorf("spec %s steps[%d]: missing call target", specID, idx)
	default:
		return nil
	}
}
