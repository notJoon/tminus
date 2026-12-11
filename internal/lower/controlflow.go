package lower

import (
	"fmt"
	"go/ast"
	"math/big"

	"github.com/notJoon/tminus/internal/ir"
)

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
	fb.fn.Body = append(fb.fn.Body, ir.If{Origin: fb.origin(fb.l.spanOf(n)), Cond: c, Then: then, Else: els})
}

func (fb *funcBuilder) shortCircuit(n ast.Node, left ir.Operand, or bool, right func() (ir.Operand, error)) (ir.Operand, error) {
	ty := fb.l.intern(ir.BoolType{})
	tmp := ir.Local{Local: ir.LocalID(len(fb.fn.Locals))}
	fb.fn.Locals = append(fb.fn.Locals, ir.LocalDecl{Type: ty})
	assign := func(v ir.Operand) ir.Assign { return ir.Assign{Origin: fb.origin(fb.l.spanOf(n)), Dst: tmp, Src: v} }
	rhs, err := fb.capture(func() error {
		v, err := right()
		if err == nil {
			fb.fn.Body = append(fb.fn.Body, assign(v))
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
	dst := fb.allocValue(ty)
	fb.fn.Body = append(fb.fn.Body, ir.Load{Origin: fb.origin(fb.l.spanOf(n)), Dst: dst, Src: tmp})
	return ir.Value{ID: dst}, nil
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
	var cases []*ast.CaseClause
	var fallback *ast.CaseClause
	for _, stmt := range s.Body.List {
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
				return fb.lowerStmt(&ast.BlockStmt{List: fallback.Body})
			}
			return nil
		}
		c := cases[i]
		var match ir.Operand
		for _, e := range c.List {
			test := func() (ir.Operand, error) {
				v, err := fb.evalExpr(e)
				if err == nil && tag != nil {
					v = fb.emitEval(e, ir.OpEq, fb.l.intern(ir.BoolType{}), tag, v)
				}
				return v, err
			}
			var err error
			if match == nil {
				match, err = test()
			} else {
				match, err = fb.shortCircuit(e, match, true, test)
			}
			if err != nil {
				return err
			}
		}
		body, err := fb.capture(func() error { return fb.lowerStmt(&ast.BlockStmt{List: c.Body}) })
		if err != nil {
			return err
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

func (fb *funcBuilder) update(n ast.Node, lhs ast.Expr, op ir.Op, rhs ast.Expr) error {
	var place ir.Place
	switch x := lhs.(type) {
	case *ast.Ident:
		loc, err := fb.lookupLocal(x)
		if err != nil {
			return err
		}
		place = ir.Local{Local: loc}
	case *ast.IndexExpr:
		p, err := fb.indexPlace(x)
		if err != nil {
			return err
		}
		place = p
		fb.indexTraps(x, p)
	default:
		return fmt.Errorf("%s: unsupported assignment target %T", fb.l.pos(lhs), lhs)
	}
	ty, err := fb.l.lowerType(fb.l.pkg.Info.TypeOf(lhs))
	if err != nil {
		return fmt.Errorf("%s: %w", fb.l.pos(lhs), err)
	}
	dst := fb.allocValue(ty)
	fb.fn.Body = append(fb.fn.Body, ir.Load{Origin: fb.origin(fb.l.spanOf(lhs)), Dst: dst, Src: place})
	var v ir.Operand = ir.Const{Type: ty, Int: big.NewInt(1)}
	if rhs != nil {
		v, err = fb.evalExpr(rhs)
		if err != nil {
			return err
		}
	}
	v = fb.binary(n, op, ty, ir.Value{ID: dst}, v)
	fb.fn.Body = append(fb.fn.Body, ir.Assign{Origin: fb.origin(fb.l.spanOf(n)), Dst: place, Src: v})
	return nil
}
