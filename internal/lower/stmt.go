package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

func (fb *funcBuilder) lowerStmt(stmt ast.Stmt) error {
	if fb.unreachable {
		label, ok := stmt.(*ast.LabeledStmt)
		if !ok {
			return nil
		}
		id, defined := fb.labels[label.Label.Name]
		if !defined || !fb.jumpTargets[id] {
			// Consecutive labels may name the same statement.
			return fb.lowerStmt(label.Stmt)
		}
		fb.unreachable = false
	}
	err := fb.lowerReachableStmt(stmt)
	return blockError(fb.unreachable, err)
}

func (fb *funcBuilder) lowerReachableStmt(stmt ast.Stmt) error {
	switch s := stmt.(type) {
	case nil, *ast.EmptyStmt:
		return nil
	case *ast.BlockStmt:
		for _, inner := range s.List {
			if err := fb.lowerStmt(inner); err != nil {
				return err
			}
		}
		return nil
	case *ast.IfStmt:
		return fb.lowerIf(s)
	case *ast.TypeSwitchStmt:
		return fb.lowerTypeSwitch(s)
	case *ast.SwitchStmt:
		return fb.lowerSwitch(s)
	case *ast.ForStmt:
		return fb.lowerFor(s)
	case *ast.RangeStmt:
		return fb.lowerRange(s)
	case *ast.LabeledStmt:
		fb.emit(ir.Label{Origin: fb.at(s.Label), Target: fb.label(s.Label)})
		return fb.lowerStmt(s.Stmt)
	case *ast.BranchStmt:
		return fb.lowerBranch(s)
	case *ast.DeclStmt:
		return fb.lowerDecl(s)
	case *ast.IncDecStmt:
		op := ir.OpAdd
		if s.Tok == token.DEC {
			op = ir.OpSub
		}
		return fb.update(s, s.X, op, nil)
	case *ast.AssignStmt:
		return fb.lowerAssign(s)
	case *ast.ExprStmt:
		return fb.lowerExprStmt(s)
	case *ast.DeferStmt:
		return fb.lowerDefer(s)
	case *ast.ReturnStmt:
		return fb.lowerReturn(s)
	default:
		return fmt.Errorf("%s: unsupported Go statement %T", fb.l.pos(stmt), stmt)
	}
}

func (fb *funcBuilder) lowerIf(s *ast.IfStmt) error {
	if err := fb.lowerStmt(s.Init); err != nil || fb.unreachable {
		return err
	}
	if v := fb.l.pkg.Info.Types[s.Cond].Value; v != nil {
		if constant.BoolVal(v) {
			return fb.lowerStmt(s.Body)
		}
		return fb.lowerStmt(s.Else)
	}
	cond, err := fb.evalExpr(s.Cond)
	if err != nil {
		return err
	}
	then, thenStopped, err := fb.captureBranch(func() error { return fb.lowerStmt(s.Body) })
	if err != nil {
		return err
	}
	els, elseStopped, err := fb.captureBranch(func() error { return fb.lowerStmt(s.Else) })
	if err != nil {
		return err
	}
	fb.emitIf(s, cond, then, els)
	fb.unreachable = thenStopped && elseStopped
	return nil
}

func (fb *funcBuilder) lowerBranch(s *ast.BranchStmt) error {
	if s.Label == nil {
		switch {
		case s.Tok == token.BREAK && fb.breakTo.kind == breakLabel:
			fb.jump(s, fb.breakTo.label)
			return nil
		case s.Tok == token.BREAK && fb.breakTo.kind == breakLoop:
			fb.emit(ir.Break{Origin: fb.at(s)})
			return nil
		case s.Tok == token.CONTINUE && fb.inLoop:
			fb.emit(ir.Continue{Origin: fb.at(s)})
			return nil
		}
	}
	if s.Tok != token.GOTO {
		return fmt.Errorf("%s: unsupported %s statement", fb.l.pos(s), s.Tok)
	}
	if fb.l.pkg.Info.Uses[s.Label].Pos() <= s.Pos() {
		return fmt.Errorf("%s: backward goto %s", fb.l.pos(s), s.Label)
	}
	fb.jump(s, fb.label(s.Label))
	return nil
}

func (fb *funcBuilder) lowerExprStmt(s *ast.ExprStmt) error {
	if fb.harness {
		kind, arg, err := fb.harnessStatement(s)
		if err != nil {
			return err
		}
		if kind == intrinsicAssert {
			return fb.lowerAssert(s, arg)
		}
		if kind != intrinsicNone {
			return fmt.Errorf("%s: %s requires a leading harness statement", fb.l.pos(s), kind)
		}
	}
	call, ok := s.X.(*ast.CallExpr)
	if !ok {
		return fmt.Errorf("%s: unsupported expression statement", fb.l.pos(s))
	}
	_, err := fb.call(call)
	return err
}

func (fb *funcBuilder) lowerReturn(s *ast.ReturnStmt) error {
	vals, err := fb.exprList(s.Results)
	if err != nil {
		return err
	}
	if len(fb.defers) == 0 && len(s.Results) == 0 {
		for _, loc := range fb.results {
			vals = append(vals, fb.load(s, fb.fn.Locals[loc].Type, ir.Local{Local: loc}))
		}
	}
	for i, v := range vals {
		vals[i], err = fb.coerceAt(s, v, fb.resultTypes.At(i).Type())
		if err != nil {
			return fmt.Errorf("%s: %w", fb.l.pos(s), err)
		}
	}
	if len(fb.defers) > 0 {
		if fb.epilogue == nil {
			label := ir.LabelID(fb.fn.Labels)
			fb.fn.Labels++
			fb.epilogue = &label
		}
		for i, val := range vals {
			if i == len(fb.results) {
				fb.results = append(fb.results, fb.addLocalDecl("", fb.fn.Results[i], nil))
			}
			fb.emit(ir.Assign{Origin: fb.at(s), Dst: ir.Local{Local: fb.results[i]}, Src: val})
		}
		fb.jump(s, *fb.epilogue)
		return nil
	}
	fb.emit(ir.Return{Origin: fb.at(s), Vals: vals})
	return nil
}

func (fb *funcBuilder) lowerDefer(s *ast.DeferStmt) error {
	if fb.inLoop {
		return fmt.Errorf("%s: unsupported defer inside loop", fb.l.pos(s))
	}
	emit, err := fb.prepareDeferredAction(s)
	if err != nil || emit == nil {
		return err
	}
	active := fb.tempLocal(fb.l.types.boolType())
	fb.emit(ir.Assign{
		Origin: fb.at(s),
		Dst:    active,
		Src:    ir.Const{Type: fb.l.types.boolType(), Bool: true},
	})
	action, err := fb.capture(func() error {
		cond := fb.load(s, fb.l.types.boolType(), active)
		body, err := fb.capture(emit)
		if err != nil {
			return err
		}
		fb.emitIf(s, cond, body, nil)
		return nil
	})
	if err != nil {
		return err
	}
	fb.defers = append(fb.defers, ir.Unwind{Origin: fb.at(s), Body: action})
	return nil
}

func (fb *funcBuilder) prepareDeferredAction(s *ast.DeferStmt) (func() error, error) {
	info := fb.l.pkg.Info
	if f, sel := frontend.CalleeFunc(info, s.Call.Fun); isSyncMutexOp(f) {
		ptr, err := fb.evalMutexReceiver(s.Call, sel)
		if err != nil || ptr == nil {
			return nil, err
		}
		ty := fb.operandType(ptr)
		saved := fb.tempLocal(ty)
		fb.emit(ir.Assign{Origin: fb.at(s), Dst: saved, Src: ptr})
		return func() error {
			fb.nilTrap(s.Call, fb.load(s, ty, saved))
			return nil
		}, nil
	}
	if lit, ok := ast.Unparen(s.Call.Fun).(*ast.FuncLit); ok {
		if len(s.Call.Args) > 0 {
			return nil, fmt.Errorf("%s: unsupported defer func literal with arguments", fb.l.pos(s))
		}
		var bad ast.Node
		ast.Inspect(lit.Body, func(n ast.Node) bool {
			if bad != nil {
				return false
			}
			switch n.(type) {
			case *ast.ReturnStmt, *ast.DeferStmt:
				bad = n
				return false
			}
			return true
		})
		if bad != nil {
			return nil, fmt.Errorf("%s: unsupported %T inside deferred func literal", fb.l.pos(bad), bad)
		}
		return func() error { return fb.lowerStmt(lit.Body) }, nil
	}
	return fb.prepareDeferredCall(s)
}

func (fb *funcBuilder) emitDefers(origin ast.Node) {
	if fb.epilogue != nil {
		fb.emit(ir.Label{Origin: fb.at(origin), Target: *fb.epilogue})
	}
	for i := len(fb.defers) - 1; i >= 0; i-- {
		fb.emit(fb.defers[i])
	}
	if fb.epilogue != nil {
		var vals []ir.Operand
		for _, loc := range fb.results {
			vals = append(vals, fb.load(origin, fb.fn.Locals[loc].Type, ir.Local{Local: loc}))
		}
		fb.emit(ir.Return{Origin: fb.at(origin), Vals: vals})
	}
}

func (fb *funcBuilder) lowerDecl(s *ast.DeclStmt) error {
	decl, ok := s.Decl.(*ast.GenDecl)
	if ok && (decl.Tok == token.CONST || decl.Tok == token.TYPE) {
		return nil // go/types supplies folded constants and resolves local types at each use.
	}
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
			if err := fb.lowerAssign(&ast.AssignStmt{Lhs: lhs, Tok: token.DEFINE, Rhs: v.Values}); err != nil {
				return err
			}
			continue
		}
		for _, n := range v.Names {
			if n.Name != "_" {
				locID, err := fb.addLocal(fb.l.pkg.Info.Defs[n].(*types.Var), fb.l.spanOf(n))
				if err != nil {
					return fmt.Errorf("%s: %w", fb.l.pos(n), err)
				}
				if fb.inLoop {
					fb.emit(ir.Assign{
						Origin: fb.at(n),
						Dst:    ir.Local{Local: locID},
						Src:    ir.Const{Type: fb.fn.Locals[locID].Type},
					})
				}
			}
		}
	}
	return nil
}

func (fb *funcBuilder) lowerAssign(s *ast.AssignStmt) error {
	if s.Tok != token.DEFINE && s.Tok != token.ASSIGN {
		op := callclosure.AssignOp(s.Tok)
		if op == "" {
			return fmt.Errorf("%s: unsupported assignment operator %s", fb.l.pos(s), s.Tok)
		}
		return fb.update(s, s.Lhs[0], op, s.Rhs[0])
	}
	places, err := fb.assignmentPlaces(s.Lhs, s.Rhs)
	if err != nil {
		return err
	}
	rhsOps, err := fb.exprList(s.Rhs)
	if err != nil {
		return err
	}
	return fb.commitAssign(s, s.Lhs, places, rhsOps)
}

// Capture destination addresses before evaluating the right side.
func (fb *funcBuilder) assignmentPlaces(targets, rhs []ast.Expr) ([]loweredPlace, error) {
	if err := fb.order.CheckAssign(targets, rhs); err != nil {
		return nil, err
	}
	places := make([]loweredPlace, len(targets))
	for i, lhs := range targets {
		if _, ok := ast.Unparen(lhs).(*ast.Ident); ok {
			continue
		}
		p, err := fb.place(lhs)
		if err != nil {
			return nil, err
		}
		places[i] = p
	}
	return places, nil
}

func (fb *funcBuilder) commitAssign(s ast.Node, targets []ast.Expr, places []loweredPlace, rhsOps []ir.Operand) error {
	if len(rhsOps) != len(targets) {
		return fmt.Errorf("%s: assignment arity", fb.l.pos(s))
	}
	stmtSpan := fb.l.spanOf(s)
	for i, lhs := range targets {
		src, err := fb.coerceAt(lhs, rhsOps[i], fb.l.pkg.Info.TypeOf(lhs))
		if err != nil {
			return fmt.Errorf("%s: %w", fb.l.pos(lhs), err)
		}
		if p := places[i]; p.Place != nil {
			fb.placeTraps(lhs, p)
			fb.emit(ir.Assign{Origin: fb.origin(stmtSpan), Dst: p.Place, Src: src})
			continue
		}
		ident := ast.Unparen(lhs).(*ast.Ident)
		if ident.Name == "_" {
			continue
		}
		// Defs holds a Var only for names this := newly declares.
		if v, ok := fb.l.pkg.Info.Defs[ident].(*types.Var); ok {
			locID, err := fb.addLocal(v, fb.l.spanOf(ident))
			if err != nil {
				return err
			}
			fb.emit(ir.Assign{Origin: fb.origin(stmtSpan), Dst: ir.Local{Local: locID}, Src: src})
			continue
		}
		if v, ok := fb.l.pkg.Info.Uses[ident].(*types.Var); ok {
			if gid, ok := fb.l.globalIDs[v]; ok {
				fb.emit(ir.Assign{Origin: fb.origin(stmtSpan), Dst: ir.Global{Global: gid}, Src: src})
				continue
			}
		}
		locID, err := fb.lookupLocal(ident)
		if err != nil {
			return err
		}
		fb.emit(ir.Assign{Origin: fb.origin(stmtSpan), Dst: ir.Local{Local: locID}, Src: src})
	}
	return nil
}

func (fb *funcBuilder) update(n ast.Node, lhs ast.Expr, op ir.Op, rhs ast.Expr) error {
	if err := fb.order.CheckUpdate(n, lhs, rhs); err != nil {
		return err
	}
	place, err := fb.place(lhs)
	if err != nil {
		return err
	}
	fb.placeTraps(lhs, place)
	ty, err := fb.l.types.lower(fb.l.pkg.Info.TypeOf(lhs))
	if err != nil {
		return fmt.Errorf("%s: %w", fb.l.pos(lhs), err)
	}
	old := fb.load(lhs, ty, place.Place)
	var v ir.Operand = ir.Const{Type: ty, Int: big.NewInt(1)}
	if count, ok := fb.untypedShiftCount(op, rhs); ok {
		v = count
	} else if rhs != nil {
		v, err = fb.evalExpr(rhs)
		if err != nil {
			return err
		}
	}
	fb.emit(ir.Assign{Origin: fb.at(n), Dst: place.Place, Src: fb.binary(n, op, ty, old, v)})
	return nil
}

func (fb *funcBuilder) jump(s ast.Stmt, target ir.LabelID) {
	fb.jumpTargets[target] = true
	fb.emit(ir.Jump{Origin: fb.at(s), Target: target})
}

func (fb *funcBuilder) label(id *ast.Ident) ir.LabelID {
	if target, ok := fb.labels[id.Name]; ok {
		return target
	}
	target := ir.LabelID(fb.fn.Labels)
	fb.labels[id.Name] = target
	fb.fn.Labels++
	return target
}

func rangeReadsElement(s *ast.RangeStmt) bool {
	id, _ := ast.Unparen(s.Value).(*ast.Ident)
	return s.Value != nil && (id == nil || id.Name != "_")
}

// len(array) is constant unless its operand contains a nonconstant call or receive.
func constantArrayLen(info *types.Info, expr ast.Expr) bool {
	ok := true
	ast.Inspect(expr, func(n ast.Node) bool {
		switch e := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if info.Types[e].Value != nil {
				return false
			}
			if !info.Types[e.Fun].IsType() {
				ok = false
			}
		case *ast.UnaryExpr:
			if e.Op == token.ARROW {
				ok = false
			}
		}
		return ok
	})
	return ok
}

func (fb *funcBuilder) lowerRange(s *ast.RangeStmt) error {
	if v := fb.order.AddressedIn(s.Pos(), s.End()); v != nil {
		return fmt.Errorf("%s: unsupported address of loop variable %s", fb.l.pos(s), v.Name())
	}
	xType := fb.l.pkg.Info.TypeOf(s.X).Underlying()
	idxTy := fb.l.types.int64Type()
	boolTy := fb.l.types.boolType()
	if p, ok := xType.(*types.Pointer); ok && !rangeReadsElement(s) {
		xType = p.Elem().Underlying()
	}
	switch t := xType.(type) {
	case *types.Slice:
		return fb.lowerRangeSlice(s, idxTy, boolTy)
	case *types.Array:
		return fb.lowerRangeArray(s, t, idxTy, boolTy)
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return fb.lowerRangeString(s, idxTy, boolTy)
		}
		return fb.lowerRangeInt(s, t, boolTy)
	default:
		return fmt.Errorf("%s: unsupported Go statement *ast.RangeStmt over %s", fb.l.pos(s), xType)
	}
}

func (fb *funcBuilder) lowerRangeSlice(s *ast.RangeStmt, idxTy, boolTy ir.TypeID) error {
	sv, err := fb.evalExpr(s.X)
	if err != nil {
		return err
	}
	sliceLocal := fb.tempLocal(fb.operandType(sv))
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: sliceLocal, Src: sv})
	lenOp := fb.emitEval(s.X, ir.OpLen, idxTy, fb.load(s.X, fb.operandType(sv), sliceLocal))
	limLocal := fb.tempLocal(idxTy)
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: limLocal, Src: lenOp})
	if !rangeReadsElement(s) {
		return fb.lowerRangeLoop(s, idxTy, boolTy, limLocal, nil)
	}
	slice, err := fb.requireSlice(s.X, sv)
	if err != nil {
		return err
	}
	return fb.lowerRangeLoop(s, idxTy, boolTy, limLocal, func(idx ir.Operand) ir.Operand {
		sl := fb.load(s.X, fb.fn.Locals[sliceLocal.Local].Type, sliceLocal)
		return fb.load(s.X, slice.Elem, ir.SliceIndex{Slice: sl, Index: idx})
	})
}

func (fb *funcBuilder) lowerRangeArray(s *ast.RangeStmt, t *types.Array, idxTy, boolTy ir.TypeID) error {
	limLocal := fb.tempLocal(idxTy)
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: limLocal, Src: ir.Const{Type: idxTy, Int: big.NewInt(t.Len())}})
	if !rangeReadsElement(s) {
		if !constantArrayLen(fb.l.pkg.Info, s.X) {
			if _, err := fb.evalExpr(s.X); err != nil {
				return err
			}
		}
		return fb.lowerRangeLoop(s, idxTy, boolTy, limLocal, nil)
	}
	av, err := fb.evalExpr(s.X)
	if err != nil {
		return err
	}
	arrLocal := fb.tempLocal(fb.operandType(av))
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: arrLocal, Src: av})
	elemTy, err := fb.l.types.lower(t.Elem())
	if err != nil {
		return fmt.Errorf("%s: %w", fb.l.pos(s.X), err)
	}
	return fb.lowerRangeLoop(s, idxTy, boolTy, limLocal, func(idx ir.Operand) ir.Operand {
		return fb.load(s.X, elemTy, ir.Index{Base: arrLocal, Index: idx})
	})
}

func (fb *funcBuilder) lowerRangeString(s *ast.RangeStmt, idxTy, boolTy ir.TypeID) error {
	sv, err := fb.evalExpr(s.X)
	if err != nil {
		return err
	}
	strTy := fb.operandType(sv)
	strLocal := fb.tempLocal(strTy)
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: strLocal, Src: sv})
	limLocal := fb.tempLocal(idxTy)
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: limLocal, Src: fb.emitEval(s.X, ir.OpLen, idxTy, fb.load(s.X, strTy, strLocal))})

	byteTy, err := fb.l.types.lower(types.Typ[types.Byte])
	if err != nil {
		return fmt.Errorf("%s: %w", fb.l.pos(s.X), err)
	}
	runeTy, err := fb.l.types.lower(types.Typ[types.Rune])
	if err != nil {
		return fmt.Errorf("%s: %w", fb.l.pos(s.X), err)
	}

	idxLocal := fb.tempLocal(idxTy)
	fb.emit(ir.Assign{Origin: fb.at(s), Dst: idxLocal, Src: ir.Const{Type: idxTy, Int: big.NewInt(0)}})
	stepLocal := fb.tempLocal(idxTy)
	readsElem := rangeReadsElement(s)

	var cond ir.Operand
	head, err := fb.capture(func() error {
		cur := fb.load(s, idxTy, idxLocal)
		lim := fb.load(s, idxTy, limLocal)
		cond = fb.emitEval(s, ir.OpLt, boolTy, cur, lim)
		return nil
	})
	if err != nil {
		return err
	}

	body, err := fb.capture(func() error {
		inLoop := fb.inLoop
		fb.inLoop = true
		defer func() { fb.inLoop = inLoop }()
		defer fb.setBreak(breakTo{kind: breakLoop})()

		runeLocal := fb.tempLocal(runeTy)
		fb.emitUTF8Decode(s, strLocal, strTy, idxLocal, limLocal, runeLocal, stepLocal, idxTy, byteTy, runeTy, boolTy, readsElem)

		if s.Key != nil {
			idx := fb.load(s.Key, idxTy, idxLocal)
			lhs := []ast.Expr{s.Key}
			vals := []ir.Operand{idx}
			if readsElem {
				lhs = append(lhs, s.Value)
				vals = append(vals, fb.load(s.Value, runeTy, runeLocal))
			}
			places, err := fb.assignmentPlaces(lhs, nil)
			if err != nil {
				return err
			}
			if err := fb.commitAssign(s, lhs, places, vals); err != nil {
				return err
			}
		}
		return fb.lowerStmt(s.Body)
	})
	if err != nil {
		return err
	}

	post, err := fb.capture(func() error {
		cur := fb.load(s, idxTy, idxLocal)
		step := fb.load(s, idxTy, stepLocal)
		next := fb.emitEval(s, ir.OpAdd, idxTy, cur, step)
		fb.emit(ir.Assign{Origin: fb.at(s), Dst: idxLocal, Src: next})
		return nil
	})
	if err != nil {
		return err
	}

	fb.emit(ir.Loop{Origin: fb.at(s), Head: head, Cond: cond, Body: body, Post: post})
	return nil
}

// emitUTF8Decode lowers Go's exact UTF-8 rune decoding at strLocal[idxLocal] for range-over-string.
func (fb *funcBuilder) emitUTF8Decode(
	s ast.Node,
	strLocal ir.Local, strTy ir.TypeID,
	idxLocal, limLocal, runeLocal, stepLocal ir.Local,
	idxTy, byteTy, runeTy, boolTy ir.TypeID,
	needRune bool,
) {
	cInt := func(n int64) ir.Operand { return ir.Const{Type: idxTy, Int: big.NewInt(n)} }
	cByte := func(n int64) ir.Operand { return ir.Const{Type: byteTy, Int: big.NewInt(n)} }
	cRune := func(n int64) ir.Operand { return ir.Const{Type: runeTy, Int: big.NewInt(n)} }
	boolAnd := func(a, b ir.Operand) ir.Operand {
		tmp := fb.tempLocal(boolTy)
		fb.emitIf(s, a,
			ir.Block{ir.Assign{Origin: fb.at(s), Dst: tmp, Src: b}},
			ir.Block{ir.Assign{Origin: fb.at(s), Dst: tmp, Src: ir.Const{Type: boolTy, Bool: false}}},
		)
		return fb.load(s, boolTy, tmp)
	}
	inRange := func(b ir.Operand, lo, hi int64) ir.Operand {
		ge := fb.emitEval(s, ir.OpGe, boolTy, b, cByte(lo))
		le := fb.emitEval(s, ir.OpLe, boolTy, b, cByte(hi))
		return boolAnd(ge, le)
	}
	inCont := func(b ir.Operand) ir.Operand { return inRange(b, 0x80, 0xBF) }
	byteAt := func(offset int64) ir.Operand {
		str := fb.load(s, strTy, strLocal)
		idx := fb.load(s, idxTy, idxLocal)
		if offset > 0 {
			idx = fb.emitEval(s, ir.OpAdd, idxTy, idx, cInt(offset))
		}
		return fb.emitEval(s, ir.OpStrIndex, byteTy, str, idx)
	}
	subByte := func(b ir.Operand, base int64) ir.Operand {
		r := fb.emitEval(s, ir.OpConvert, runeTy, b)
		return fb.emitEval(s, ir.OpSub, runeTy, r, cRune(base))
	}

	fb.emit(ir.Assign{Origin: fb.at(s), Dst: stepLocal, Src: cInt(1)})
	if needRune {
		fb.emit(ir.Assign{Origin: fb.at(s), Dst: runeLocal, Src: cRune(0xFFFD)})
	}

	b0 := byteAt(0)
	isASCII := fb.emitEval(s, ir.OpLt, boolTy, b0, cByte(0x80))
	asciiThen, _ := fb.capture(func() error {
		if needRune {
			r := fb.emitEval(s, ir.OpConvert, runeTy, b0)
			fb.emit(ir.Assign{Origin: fb.at(s), Dst: runeLocal, Src: r})
		}
		return nil
	})
	nonASCIIElse, _ := fb.capture(func() error {
		cur := fb.load(s, idxTy, idxLocal)
		lim := fb.load(s, idxTy, limLocal)
		rem := fb.emitEval(s, ir.OpSub, idxTy, lim, cur)

		// 2-byte: 0xC2..0xDF
		is2 := boolAnd(inRange(b0, 0xC2, 0xDF), fb.emitEval(s, ir.OpGe, boolTy, rem, cInt(2)))
		then2, _ := fb.capture(func() error {
			b1 := byteAt(1)
			ok1 := inCont(b1)
			body2, _ := fb.capture(func() error {
				fb.emit(ir.Assign{Origin: fb.at(s), Dst: stepLocal, Src: cInt(2)})
				if needRune {
					p0 := fb.emitEval(s, ir.OpMul, runeTy, subByte(b0, 0xC0), cRune(64))
					r := fb.emitEval(s, ir.OpAdd, runeTy, p0, subByte(b1, 0x80))
					fb.emit(ir.Assign{Origin: fb.at(s), Dst: runeLocal, Src: r})
				}
				return nil
			})
			fb.emitIf(s, ok1, body2, nil)
			return nil
		})
		else2, _ := fb.capture(func() error {
			// 3-byte: 0xE0..0xEF
			is3 := boolAnd(inRange(b0, 0xE0, 0xEF), fb.emitEval(s, ir.OpGe, boolTy, rem, cInt(3)))
			then3, _ := fb.capture(func() error {
				b1 := byteAt(1)
				b2 := byteAt(2)
				// b0 == 0xE0 -> b1 in 0xA0..0xBF; b0 == 0xED -> b1 in 0x80..0x9F; else 0x80..0xBF
				isE0 := fb.emitEval(s, ir.OpEq, boolTy, b0, cByte(0xE0))
				isED := fb.emitEval(s, ir.OpEq, boolTy, b0, cByte(0xED))
				b1Lo := fb.tempLocal(byteTy)
				b1Hi := fb.tempLocal(byteTy)
				fb.emit(ir.Assign{Origin: fb.at(s), Dst: b1Lo, Src: cByte(0x80)})
				fb.emit(ir.Assign{Origin: fb.at(s), Dst: b1Hi, Src: cByte(0xBF)})
				fb.emitIf(s, isE0, ir.Block{ir.Assign{Origin: fb.at(s), Dst: b1Lo, Src: cByte(0xA0)}}, nil)
				fb.emitIf(s, isED, ir.Block{ir.Assign{Origin: fb.at(s), Dst: b1Hi, Src: cByte(0x9F)}}, nil)
				ok1 := boolAnd(
					fb.emitEval(s, ir.OpGe, boolTy, b1, fb.load(s, byteTy, b1Lo)),
					fb.emitEval(s, ir.OpLe, boolTy, b1, fb.load(s, byteTy, b1Hi)),
				)
				ok12 := boolAnd(ok1, inCont(b2))
				body3, _ := fb.capture(func() error {
					fb.emit(ir.Assign{Origin: fb.at(s), Dst: stepLocal, Src: cInt(3)})
					if needRune {
						p0 := fb.emitEval(s, ir.OpMul, runeTy, subByte(b0, 0xE0), cRune(4096))
						p1 := fb.emitEval(s, ir.OpMul, runeTy, subByte(b1, 0x80), cRune(64))
						r := fb.emitEval(s, ir.OpAdd, runeTy, fb.emitEval(s, ir.OpAdd, runeTy, p0, p1), subByte(b2, 0x80))
						fb.emit(ir.Assign{Origin: fb.at(s), Dst: runeLocal, Src: r})
					}
					return nil
				})
				fb.emitIf(s, ok12, body3, nil)
				return nil
			})
			else3, _ := fb.capture(func() error {
				// 4-byte: 0xF0..0xF4
				is4 := boolAnd(inRange(b0, 0xF0, 0xF4), fb.emitEval(s, ir.OpGe, boolTy, rem, cInt(4)))
				then4, _ := fb.capture(func() error {
					b1 := byteAt(1)
					b2 := byteAt(2)
					b3 := byteAt(3)
					// b0 == 0xF0 -> b1 in 0x90..0xBF; b0 == 0xF4 -> b1 in 0x80..0x8F; else 0x80..0xBF
					isF0 := fb.emitEval(s, ir.OpEq, boolTy, b0, cByte(0xF0))
					isF4 := fb.emitEval(s, ir.OpEq, boolTy, b0, cByte(0xF4))
					b1Lo := fb.tempLocal(byteTy)
					b1Hi := fb.tempLocal(byteTy)
					fb.emit(ir.Assign{Origin: fb.at(s), Dst: b1Lo, Src: cByte(0x80)})
					fb.emit(ir.Assign{Origin: fb.at(s), Dst: b1Hi, Src: cByte(0xBF)})
					fb.emitIf(s, isF0, ir.Block{ir.Assign{Origin: fb.at(s), Dst: b1Lo, Src: cByte(0x90)}}, nil)
					fb.emitIf(s, isF4, ir.Block{ir.Assign{Origin: fb.at(s), Dst: b1Hi, Src: cByte(0x8F)}}, nil)
					ok1 := boolAnd(
						fb.emitEval(s, ir.OpGe, boolTy, b1, fb.load(s, byteTy, b1Lo)),
						fb.emitEval(s, ir.OpLe, boolTy, b1, fb.load(s, byteTy, b1Hi)),
					)
					ok23 := boolAnd(inCont(b2), inCont(b3))
					ok123 := boolAnd(ok1, ok23)
					body4, _ := fb.capture(func() error {
						fb.emit(ir.Assign{Origin: fb.at(s), Dst: stepLocal, Src: cInt(4)})
						if needRune {
							p0 := fb.emitEval(s, ir.OpMul, runeTy, subByte(b0, 0xF0), cRune(262144))
							p1 := fb.emitEval(s, ir.OpMul, runeTy, subByte(b1, 0x80), cRune(4096))
							p2 := fb.emitEval(s, ir.OpMul, runeTy, subByte(b2, 0x80), cRune(64))
							r := fb.emitEval(s, ir.OpAdd, runeTy, fb.emitEval(s, ir.OpAdd, runeTy, fb.emitEval(s, ir.OpAdd, runeTy, p0, p1), p2), subByte(b3, 0x80))
							fb.emit(ir.Assign{Origin: fb.at(s), Dst: runeLocal, Src: r})
						}
						return nil
					})
					fb.emitIf(s, ok123, body4, nil)
					return nil
				})
				fb.emitIf(s, is4, then4, nil)
				return nil
			})
			fb.emitIf(s, is3, then3, else3)
			return nil
		})
		fb.emitIf(s, is2, then2, else2)
		return nil
	})
	fb.emitIf(s, isASCII, asciiThen, nonASCIIElse)
}

func (fb *funcBuilder) lowerRangeInt(s *ast.RangeStmt, t *types.Basic, boolTy ir.TypeID) error {
	if t.Info()&types.IsInteger == 0 {
		return fmt.Errorf("%s: unsupported range over %s", fb.l.pos(s), t)
	}
	nv, err := fb.evalExpr(s.X)
	if err != nil {
		return err
	}
	keyTy := fb.operandType(nv)
	limLocal := fb.tempLocal(keyTy)
	fb.emit(ir.Assign{Origin: fb.at(s.X), Dst: limLocal, Src: nv})
	return fb.lowerRangeLoop(s, keyTy, boolTy, limLocal, nil)
}

func (fb *funcBuilder) lowerRangeLoop(
	s *ast.RangeStmt,
	idxTy, boolTy ir.TypeID,
	limLocal ir.Local,
	readElem func(idx ir.Operand) ir.Operand,
) error {
	idxLocal := fb.tempLocal(idxTy)
	fb.emit(ir.Assign{Origin: fb.at(s), Dst: idxLocal, Src: ir.Const{Type: idxTy, Int: big.NewInt(0)}})

	var cond ir.Operand
	head, err := fb.capture(func() error {
		cur := fb.load(s, idxTy, idxLocal)
		lim := fb.load(s, idxTy, limLocal)
		cond = fb.emitEval(s, ir.OpLt, boolTy, cur, lim)
		return nil
	})
	if err != nil {
		return err
	}

	body, err := fb.capture(func() error {
		inLoop := fb.inLoop
		fb.inLoop = true
		defer func() { fb.inLoop = inLoop }()
		defer fb.setBreak(breakTo{kind: breakLoop})()
		if s.Key != nil {
			idx := fb.load(s.Key, idxTy, idxLocal)
			lhs := []ast.Expr{s.Key}
			vals := []ir.Operand{idx}
			if rangeReadsElement(s) {
				if readElem == nil {
					return fmt.Errorf("%s: unsupported range value binding", fb.l.pos(s.Value))
				}
				lhs = append(lhs, s.Value)
				vals = append(vals, readElem(idx))
			}
			places, err := fb.assignmentPlaces(lhs, nil)
			if err != nil {
				return err
			}
			if err := fb.commitAssign(s, lhs, places, vals); err != nil {
				return err
			}
		}
		return fb.lowerStmt(s.Body)
	})
	if err != nil {
		return err
	}

	post, err := fb.capture(func() error {
		cur := fb.load(s, idxTy, idxLocal)
		next := fb.emitEval(s, ir.OpAdd, idxTy, cur, ir.Const{Type: idxTy, Int: big.NewInt(1)})
		fb.emit(ir.Assign{Origin: fb.at(s), Dst: idxLocal, Src: next})
		return nil
	})
	if err != nil {
		return err
	}

	fb.emit(ir.Loop{Origin: fb.at(s), Head: head, Cond: cond, Body: body, Post: post})
	return nil
}

func (fb *funcBuilder) lowerFor(s *ast.ForStmt) error {
	if v := fb.order.AddressedIn(s.Pos(), s.End()); v != nil {
		return fmt.Errorf("%s: unsupported address of loop variable %s", fb.l.pos(s), v.Name())
	}
	if err := fb.lowerStmt(s.Init); err != nil || fb.unreachable {
		return err
	}
	var cond ir.Operand = ir.Const{Type: fb.l.types.boolType(), Bool: true}
	// The loop head must produce a condition even when its evaluation stops.
	head, _, err := fb.captureFlow(func() error {
		if s.Cond == nil {
			return nil
		}
		var err error
		cond, err = fb.evalExpr(s.Cond)
		return err
	})
	if err != nil {
		return err
	}
	body, err := fb.capture(func() error {
		inLoop := fb.inLoop
		fb.inLoop = true
		defer func() { fb.inLoop = inLoop }()
		defer fb.setBreak(breakTo{kind: breakLoop})()
		return fb.lowerStmt(s.Body)
	})
	if err != nil {
		return err
	}
	post, err := fb.capture(func() error { return fb.lowerStmt(s.Post) })
	if err != nil {
		return err
	}
	fb.emit(ir.Loop{Origin: fb.at(s), Head: head, Cond: cond, Body: body, Post: post})
	return nil
}

func (fb *funcBuilder) lowerSwitch(s *ast.SwitchStmt) error {
	if err := fb.lowerStmt(s.Init); err != nil || fb.unreachable {
		return err
	}
	var tag ir.Operand
	if s.Tag != nil {
		v, err := fb.evalExpr(s.Tag)
		if err != nil {
			return err
		}
		tag = v
	}
	defer fb.setBreak(breakTo{})()
	return fb.switchCases(s.Body, func(e ast.Expr) (ir.Operand, error) {
		v, err := fb.evalExpr(e)
		if err == nil && tag != nil {
			return fb.equality(e, ir.OpEq, fb.l.types.boolType(), tag, v)
		}
		return v, err
	}, func(c *ast.CaseClause) error { return fb.lowerStmt(&ast.BlockStmt{List: c.Body}) })
}

func (fb *funcBuilder) switchCases(block *ast.BlockStmt, testCase func(ast.Expr) (ir.Operand, error), caseBody func(*ast.CaseClause) error) error {
	var cases []*ast.CaseClause
	var fallback *ast.CaseClause
	for _, stmt := range block.List {
		c := stmt.(*ast.CaseClause)
		if c.List == nil {
			fallback = c
			continue
		}
		cases = append(cases, c)
	}
	var chain func(int) error
	chain = func(i int) error {
		if i == len(cases) {
			if fallback != nil {
				return caseBody(fallback)
			}
			return nil
		}
		c := cases[i]
		var match ir.Operand
		for _, e := range c.List {
			var err error
			if match == nil {
				match, err = testCase(e)
			} else {
				match, err = fb.shortCircuit(e, match, true, func() (ir.Operand, error) { return testCase(e) })
			}
			if err != nil {
				return err
			}
		}
		body, bodyStopped, err := fb.captureBranch(func() error { return caseBody(c) })
		if err != nil {
			return err
		}
		if len(c.Body) == 1 {
			if _, returns := c.Body[0].(*ast.ReturnStmt); returns {
				fb.emitIf(c, match, body, nil)
				return chain(i + 1)
			}
		}
		next, nextStopped, err := fb.captureBranch(func() error { return chain(i + 1) })
		if err != nil {
			return err
		}
		fb.emitIf(c, match, body, next)
		fb.unreachable = bodyStopped && nextStopped
		return nil
	}
	return chain(0)
}

type breakKind int

const (
	breakNone breakKind = iota
	breakLoop
	breakLabel
)

type breakTo struct {
	kind  breakKind
	label ir.LabelID
}

func (fb *funcBuilder) setBreak(target breakTo) func() {
	saved := fb.breakTo
	fb.breakTo = target
	return func() { fb.breakTo = saved }
}
