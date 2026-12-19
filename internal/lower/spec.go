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

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
)

type declSlot struct {
	local ir.LocalID
	ty    ir.TypeID
}

type specBuilder struct {
	irBuilder
	callclosure.SpecSelection
	spec    *spec.Case
	decls   map[string]declSlot
	returns map[string]bool
	binds   []ir.Bind
}

func (sb *specBuilder) specOrigin(field string) ir.Origin {
	o := sb.origin(nil)
	o.Spec = &ir.SpecPath{Spec: sb.spec.ID, Field: field}
	return o
}

// harnessSpec expects a proof with safety checks for a Go proof or generated scan entry.
func harnessSpec(id string, harness ir.FuncID) ir.Spec {
	return ir.Spec{ID: id, Harness: harness, Expect: ir.ExpectUnsat, CheckSafety: true, LoopFuel: spec.DefaultMaxLoopUnroll}
}

func (l *lowerer) lowerSpec(c *spec.Case, suiteDefs []string, selected callclosure.SpecSelection) error {
	sb := &specBuilder{
		irBuilder:     l.newIRBuilder(c.ID, nil),
		SpecSelection: selected,
		spec:          c,
		decls:         make(map[string]declSlot, len(c.Decls)),
		returns:       make(map[string]bool),
		binds:         []ir.Bind{}, // serialize as [] rather than null
	}

	if err := sb.initDecls(); err != nil {
		return err
	}
	sb.lowerConds("preconditions", selected.Pre, slices.Clip(sb.binds),
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assume{Origin: o, Cond: c} })

	for i := range c.Steps {
		if err := sb.lowerStep(i, &c.Steps[i]); err != nil {
			return err
		}
		if label := c.Steps[i].Snapshot; label != "" {
			if err := sb.snapshot(label); err != nil {
				return err
			}
		}
	}
	if err := sb.snapshot("post"); err != nil {
		return err
	}

	if selected.PostSymbols[spec.PostPanicked] {
		ty := l.types.boolType()
		dst := sb.allocValue(ty)
		sb.emit(ir.Eval{Origin: sb.specOrigin("outcome"), Op: ir.OpPanicked, Dst: dst, Type: ty, Args: []ir.Operand{}})
		sb.binds = append(sb.binds, ir.Bind{Role: ir.BindPost, Name: spec.PostPanicked, Val: ir.Value{ID: dst}})
	}
	names := make(map[string]bool, len(sb.binds))
	for _, b := range sb.binds {
		if names[b.Name] {
			return fmt.Errorf("spec %s: duplicate snapshot symbol %q", c.ID, b.Name)
		}
		names[b.Name] = true
	}
	sb.lowerConds("postconditions", selected.Post, sb.binds,
		func(o ir.Origin, c ir.Operand) ir.Stmt { return ir.Assert{Origin: o, Cond: c} })

	harnessID := ir.FuncID(len(l.prog.Funcs))
	l.prog.Funcs = append(l.prog.Funcs, sb.fn)
	l.prog.Specs = append(l.prog.Specs, l.buildIRSpec(c, suiteDefs, selected, harnessID))
	return nil
}

func (l *lowerer) buildIRSpec(
	c *spec.Case,
	suiteDefs []string,
	selected callclosure.SpecSelection,
	harnessID ir.FuncID,
) ir.Spec {
	var defs []ir.RawDef
	for i, text := range suiteDefs {
		defs = append(defs, ir.RawDef{Text: text, Spec: ir.SpecPath{Spec: c.ID, Field: fmt.Sprintf("suite.smt_defs[%d]", i)}})
	}
	for i, text := range c.SMTDefs {
		defs = append(defs, ir.RawDef{Text: text, Spec: ir.SpecPath{Spec: c.ID, Field: fmt.Sprintf("smt_defs[%d]", i)}})
	}
	contracts := make(map[ir.ContractID][]ir.Predicate, len(selected.Contracts))
	for f, predicates := range selected.Contracts {
		id := *l.sel.ContractID(f)
		contracts[id] = make([]ir.Predicate, len(predicates))
		for i, p := range predicates {
			text, lits := rewriteLiterals(p, selected.Reserved)
			contracts[id][i] = ir.Predicate{
				Text:     text,
				Symbols:  slices.Sorted(maps.Keys(p.Symbols)),
				Literals: lits,
			}
		}
	}
	return ir.Spec{
		OpaqueFunction: c.OpaqueFunction,
		Opaque:         c.Opaque,
		Contracts:      contracts,
		RecursionDepth: c.RecursionDepth,
		AllowPanic:     c.Outcome == spec.OutcomePanics || c.Outcome == spec.OutcomeAny,
		SMTDefs:        defs,
		ID:             c.ID,
		Description:    c.Description,
		Harness:        harnessID,
		Expect:         c.Expect,
		CheckSafety:    *c.CheckSafety,
		SkipInit:       c.SkipInit,
		LoopFuel:       c.MaxLoopUnroll,
	}
}

func (sb *specBuilder) initDecl(field, name string, tyID ir.TypeID) ir.Value {
	valueTy := tyID
	elem, isPtr := sb.l.types.pointerElem(tyID)
	if isPtr {
		valueTy = elem
	}
	chosen := sb.allocValue(valueTy)
	locID := sb.addLocalDecl(name, tyID, nil)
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

func (sb *specBuilder) lowerStep(i int, step *spec.Step) error {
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
	calleeID, ok := sb.l.funcIDs[sb.StepCallees[i]]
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
		if slot.ty != calleeFn.Locals[calleeFn.Params[0]].Type {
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
		sb.bindValue(ir.BindPost, field, "post_"+name, calleeFn.Results[j], ir.Value{ID: dsts[j]})
	}
	return nil
}

func (sb *specBuilder) stepOperand(field, source, raw string, wantTy ir.TypeID) (ir.Operand, error) {
	typesTbl := &sb.l.types
	if slot, ok := sb.decls[raw]; ok {
		arg := sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local})
		target := typesTbl.goType(wantTy)
		if slot.ty == wantTy || target != nil && types.AssignableTo(typesTbl.goType(slot.ty), target) {
			v, err := sb.coerceGo(func() ir.Origin { return sb.specOrigin(field) }, arg, target)
			if err == nil && sb.operandType(v) == wantTy {
				return v, nil
			}
		}
		return nil, fmt.Errorf("spec %s %s: type mismatch for %q", sb.spec.ID, source, raw)
	}
	if raw == "nil" {
		switch typesTbl.base(wantTy).(type) {
		case ir.InterfaceType, ir.ExternalType, ir.SliceType:
			return ir.Const{Type: wantTy}, nil
		}
	}
	if _, ok := typesTbl.base(wantTy).(ir.StringType); ok && strings.HasPrefix(raw, `"`) {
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
	intTy, ok := typesTbl.base(wantTy).(ir.IntType)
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
		if _, isStruct := sb.l.types.base(p.ty).(ir.StructType); isStruct {
			return fmt.Errorf("spec %s %s: unsupported observed field type", sb.spec.ID, field)
		}
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: label + "_" + p.name, Val: sb.loadAt(sb.specOrigin(field), p.ty, p.place)})
	}
	return nil
}

func (sb *specBuilder) initDecls() error {
	for i, d := range sb.spec.Decls {
		ty, err := sb.l.types.lower(sb.DeclTypes[i])
		if err != nil {
			return fmt.Errorf("spec %s decls[%d]: %w", sb.spec.ID, i, err)
		}
		field := fmt.Sprintf("decls[%d]", i)
		val := sb.initDecl(field, d.Name, ty)
		sb.bindValue(ir.BindPre, field, "pre_"+d.Name, ty, val)
	}
	return sb.bindObserved("pre")
}

func (sb *specBuilder) snapshot(label string) error {
	role := ir.BindSnapshot
	if label == "post" {
		role = ir.BindPost
	}
	for i, d := range sb.spec.Decls {
		field := fmt.Sprintf("decls[%d]", i)
		name := label + "_" + d.Name
		slot := sb.decls[d.Name]
		referenced := sb.PostSymbols[name] || sb.PostSymbols[name+"_len"] || sb.PostSymbols[name+"_cap"]
		if _, ptr := sb.l.types.pointerElem(slot.ty); label == "post" && !ptr && (sb.returns[d.Name] || !referenced) {
			continue
		}
		val := sb.loadAt(sb.specOrigin(field), slot.ty, ir.Local{Local: slot.local})
		sb.bindValue(role, field, name, slot.ty, val)
	}
	return sb.bindObserved(label)
}

func rewriteLiterals(p *spec.Predicate, reserved map[string]bool) (string, []ir.LiteralBind) {
	if len(p.Literals) == 0 {
		return p.Text, nil
	}
	var text strings.Builder
	var lits []ir.LiteralBind
	start := 0
	seen := map[string]bool{}
	for _, span := range p.Literals {
		literal := hex.EncodeToString([]byte(span.Value))
		name := "$str_" + literal
		for reserved[name] {
			name += "$"
		}
		if !seen[name] {
			lits = append(lits, ir.LiteralBind{Name: name, StringHex: literal})
			seen[name] = true
		}
		text.WriteString(p.Text[start:span.Start])
		text.WriteString(" " + name + " ")
		start = span.End
	}
	text.WriteString(p.Text[start:])
	return text.String(), lits
}

func (sb *specBuilder) lowerConds(kind string, conds []*spec.Predicate, binds []ir.Bind, wrap func(ir.Origin, ir.Operand) ir.Stmt) {
	boolTy := sb.l.types.boolType()
	for j, p := range conds {
		field := fmt.Sprintf("%s[%d]", kind, j)
		dst := sb.allocValue(boolTy)
		local := slices.Clone(binds)
		for i := range local {
			local[i].Referenced = p.Symbols[local[i].Name]
		}
		text, lits := rewriteLiterals(p, sb.Reserved)
		for _, lit := range lits {
			val := ir.Const{Type: sb.l.types.stringType(), StringHex: lit.StringHex}
			local = append(local, ir.Bind{Name: lit.Name, Role: ir.BindLiteral, Referenced: true, Val: val})
		}
		sb.emit(ir.Raw{Origin: sb.specOrigin(field), Dst: dst, Text: text, Binds: local}, wrap(sb.specOrigin(field), ir.Value{ID: dst}))
	}
}

func (sb *specBuilder) bindValue(role ir.BindRole, field, name string, ty ir.TypeID, v ir.Value) {
	if _, aggregate := sb.l.types.base(ty).(ir.StructType); aggregate && !sb.Symbols[name] {
		return
	}
	if _, isSlice := sb.l.types.base(ty).(ir.SliceType); isSlice {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
		intTy := sb.l.types.int64Type()
		if sb.Symbols[name+"_len"] {
			ln := sb.allocValue(intTy)
			sb.emit(ir.Eval{Origin: sb.specOrigin(field), Dst: ln, Type: intTy, Op: ir.OpLen, Args: []ir.Operand{v}})
			sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name + "_len", Val: ir.Value{ID: ln}})
		}
		if sb.Symbols[name+"_cap"] {
			cp := sb.allocValue(intTy)
			sb.emit(ir.Eval{Origin: sb.specOrigin(field), Dst: cp, Type: intTy, Op: ir.OpCap, Args: []ir.Operand{v}})
			sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name + "_cap", Val: ir.Value{ID: cp}})
		}
		return
	}
	elem, ok := sb.l.types.pointerElem(ty)
	if !ok {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
		return
	}
	arr, ok := sb.l.types.base(elem).(ir.ArrayType)
	if !ok {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
		return
	}
	if sb.Symbols[name] {
		sb.binds = append(sb.binds, ir.Bind{Role: role, Name: name, Val: v})
	}
	elems := sb.loadAt(sb.specOrigin(field), elem, ir.Deref{Ptr: v})
	sb.binds = append(sb.binds,
		ir.Bind{Role: role, Name: name + "_ptr", Val: v},
		ir.Bind{Role: role, Name: name + "_elems_arr", Val: elems},
		ir.Bind{Role: role, Name: name + "_elems_len", Val: ir.Const{Type: sb.l.types.int64Type(), Int: big.NewInt(arr.Len)}},
	)
}

type specPlace struct {
	place ir.Place
	ty    ir.TypeID
	name  string
}

func (sb *specBuilder) fieldPath(field, path string, writing bool) (specPlace, error) {
	resolved := sb.Paths[path]
	slot := sb.decls[resolved.Root]
	p := specPlace{ir.Local{Local: slot.local}, slot.ty, resolved.Root}
	t := resolved.RootType
	for _, step := range resolved.Steps {
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			v := sb.loadAt(sb.specOrigin(field), p.ty, p.place)
			if writing {
				sb.trapAt(sb.specOrigin(field), ir.TrapNilDeref, ir.OpEq, v, ir.Const{Type: p.ty})
			}
			p.place = ir.Deref{Ptr: v}
			t = ptr.Elem()
		}
		var err error
		p, t, err = sb.advanceFieldPath(p, t, step)
		if err != nil {
			return p, err
		}
		p.ty, err = sb.l.types.lower(t)
		if err != nil {
			return p, err
		}
	}
	return p, nil
}

func (sb *specBuilder) advanceFieldPath(p specPlace, t types.Type, step callclosure.PathStep) (specPlace, types.Type, error) {
	if !step.Field {
		p.place = ir.Index{Base: p.place, Index: ir.Const{Type: sb.l.types.int64Type(), Int: big.NewInt(step.Index)}}
		p.name += fmt.Sprintf(".%d", step.Index)
		return p, t.Underlying().(*types.Array).Elem(), nil
	}
	i := int(step.Index)
	p.name += "." + frontend.FieldStruct(t).Field(i).Name()
	var err error
	p.place, t, err = sb.selectionPath(nil, p.place, t, []int{i})
	return p, t, err
}
