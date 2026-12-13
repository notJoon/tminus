package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"

	"github.com/notJoon/tminus/internal/ir"
)

func (fb *funcBuilder) lowerStmt(stmt ast.Stmt) error {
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
		if err := fb.lowerStmt(s.Init); err != nil {
			return err
		}
		if v := fb.l.expressions[ast.Unparen(s.Cond)].value; v != nil {
			if constant.BoolVal(v) {
				return fb.lowerStmt(s.Body)
			}
			return fb.lowerStmt(s.Else)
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
	case *ast.TypeSwitchStmt:
		return fb.lowerTypeSwitch(s)
	case *ast.SwitchStmt:
		return fb.lowerSwitch(s)
	case *ast.ForStmt:
		return fb.lowerFor(s)
	case *ast.LabeledStmt:
		fb.emit(ir.Label{Origin: fb.at(s.Label), Target: fb.label(s.Label)})
		return fb.lowerStmt(s.Stmt)
	case *ast.BranchStmt:
		if s.Label == nil {
			if s.Tok == token.BREAK && fb.breakTo.kind == breakLabel {
				fb.emit(ir.Jump{Origin: fb.at(s), Target: fb.breakTo.label})
				return nil
			}
			if s.Tok == token.BREAK && fb.breakTo.kind == breakLoop {
				fb.emit(ir.Break{Origin: fb.at(s)})
				return nil
			}
			if s.Tok == token.CONTINUE && fb.inLoop {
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
		fb.emit(ir.Jump{Origin: fb.at(s), Target: fb.label(s.Label)})
		return nil
	case *ast.DeclStmt:
		return fb.lowerVarDecl(s)
	case *ast.IncDecStmt:
		op := ir.OpAdd
		if s.Tok == token.DEC {
			op = ir.OpSub
		}
		return fb.update(s, s.X, op, nil)
	case *ast.AssignStmt:
		return fb.lowerAssign(s)
	case *ast.ExprStmt:
		if call, ok := s.X.(*ast.CallExpr); ok {
			_, err := fb.call(call)
			return err
		}
		return fmt.Errorf("%s: unsupported expression statement", fb.l.pos(s))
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
		for i, v := range vals {
			vals[i], err = fb.coerceGo(func() ir.Origin { return fb.at(s) }, v, fb.resultTypes.At(i).Type())
			if err != nil {
				return fmt.Errorf("%s: %w", fb.l.pos(s), err)
			}
		}
		fb.emit(ir.Return{Origin: fb.at(s), Vals: vals})
		return nil
	default:
		return fmt.Errorf("%s: unsupported Go statement %T", fb.l.pos(stmt), stmt)
	}
}

func (fb *funcBuilder) lowerVarDecl(s *ast.DeclStmt) error {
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
		op := fb.l.expressions[s].op
		if op == "" {
			return fmt.Errorf("%s: unsupported assignment operator %s", fb.l.pos(s), s.Tok)
		}
		return fb.update(s, s.Lhs[0], op, s.Rhs[0])
	}
	if err := fb.assignmentOrder(s); err != nil {
		return err
	}
	// Capture destination addresses before evaluating the right side.
	places := make([]loweredPlace, len(s.Lhs))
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
		rhsOps[i], err = fb.coerceGo(func() ir.Origin { return fb.at(lhs) }, rhsOps[i], fb.l.pkg.Info.TypeOf(lhs))
		if err != nil {
			return fmt.Errorf("%s: %w", fb.l.pos(lhs), err)
		}
		if p := places[i]; p.Place != nil {
			fb.placeTraps(lhs, p)
			fb.emit(ir.Assign{Origin: fb.origin(stmtSpan), Dst: p.Place, Src: rhsOps[i]})
			continue
		}
		ident := ast.Unparen(lhs).(*ast.Ident)
		if ident.Name == "_" {
			continue
		}

		// Defs holds a Var only for names this := newly declares. Redeclared
		// names and plain = targets resolve through Uses.
		var locID ir.LocalID
		if v, ok := fb.l.pkg.Info.Defs[ident].(*types.Var); ok {
			locID, err = fb.addLocal(v, fb.l.spanOf(ident))
		} else {
			locID, err = fb.lookupLocal(ident)
		}
		if err != nil {
			return err
		}
		fb.emit(ir.Assign{
			Origin: fb.origin(stmtSpan),
			Dst:    ir.Local{Local: locID},
			Src:    rhsOps[i],
		})
	}
	return nil
}

func (fb *funcBuilder) update(n ast.Node, lhs ast.Expr, op ir.Op, rhs ast.Expr) error {
	if rhs != nil && fb.effects(rhs).calls > 0 && fb.effects(lhs).read {
		return fmt.Errorf("%s: unsupported compound assignment evaluation order", fb.l.pos(n))
	}
	place, err := fb.place(lhs)
	if err != nil {
		return err
	}
	fb.placeTraps(lhs, place)
	ty, err := fb.l.lowerType(fb.l.pkg.Info.TypeOf(lhs))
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
	v = fb.binary(n, op, ty, old, v)
	fb.emit(ir.Assign{Origin: fb.at(n), Dst: place.Place, Src: v})
	return nil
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

func (fb *funcBuilder) capture(lower func() error) (ir.Block, error) {
	outer := fb.fn.Body
	fb.fn.Body = nil
	err := lower()
	block := fb.fn.Body
	fb.fn.Body = outer
	return block, err
}

func (fb *funcBuilder) emitIf(n ast.Node, c ir.Operand, then, els ir.Block) {
	fb.emit(ir.If{Origin: fb.at(n), Cond: c, Then: then, Else: els})
}

func (fb *funcBuilder) shortCircuit(n ast.Node, left ir.Operand, or bool, right func() (ir.Operand, error)) (ir.Operand, error) {
	ty := fb.l.intern(ir.BoolType{})
	tmp := ir.Local{Local: fb.addSpecLocal("", ty)}
	assign := func(v ir.Operand) ir.Assign { return ir.Assign{Origin: fb.at(n), Dst: tmp, Src: v} }
	rhs, err := fb.capture(func() error {
		v, err := right()
		if err == nil {
			fb.emit(assign(v))
		}
		return err
	})
	if err != nil {
		return nil, err
	}
	fixed := ir.Block{assign(ir.Const{Type: ty, Bool: or})}
	if or {
		fb.emitIf(n, left, fixed, rhs)
	} else {
		fb.emitIf(n, left, rhs, fixed)
	}
	return fb.load(n, ty, tmp), nil
}

func (fb *funcBuilder) lowerFor(s *ast.ForStmt) error {
	// Loop-local addresses need a fresh storage object on each iteration.
	for v := range fb.addressed {
		if v.Pos() >= s.Pos() && v.Pos() < s.End() {
			return fmt.Errorf("%s: unsupported address of loop variable %s", fb.l.pos(s), v.Name())
		}
	}
	if err := fb.lowerStmt(s.Init); err != nil {
		return err
	}
	var cond ir.Operand = ir.Const{Type: fb.l.intern(ir.BoolType{}), Bool: true}
	head, err := fb.capture(func() error {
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
	fb.emit(ir.Loop{
		Origin: fb.at(s),
		Head:   head,
		Cond:   cond,
		Body:   body,
		Post:   post,
	})
	return nil
}

func (fb *funcBuilder) lowerSwitch(s *ast.SwitchStmt) error {
	if err := fb.lowerStmt(s.Init); err != nil {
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
			return fb.equality(e, ir.OpEq, fb.l.intern(ir.BoolType{}), tag, v)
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
		} else {
			cases = append(cases, c)
		}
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
		body, err := fb.capture(func() error { return caseBody(c) })
		if err != nil {
			return err
		}
		// A returning case cannot reach the next test. Keep such switch tables flat.
		if len(c.Body) == 1 {
			if _, returns := c.Body[0].(*ast.ReturnStmt); returns {
				fb.emitIf(c, match, body, nil)
				return chain(i + 1)
			}
		}
		next, err := fb.capture(func() error { return chain(i + 1) })
		if err != nil {
			return err
		}
		fb.emitIf(c, match, body, next)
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
