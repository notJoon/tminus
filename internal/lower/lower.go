package lower

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/token"
	"go/types"
	"math/big"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// Lower translates a type-checked Go package and suite spec into an unchecked CoreDraft.
func Lower(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (*CoreDraft, error) {
	if pkg == nil {
		return nil, errors.New("nil TypedPackage")
	}
	if suite == nil {
		return nil, errors.New("nil SuiteSpec")
	}
	if len(suite.SMTDefs) > 0 {
		return nil, errors.New("suite smt_defs are not supported yet")
	}

	l := &lowerer{
		pkg:       pkg,
		fileIDs:   make(map[*token.File]ir.FileID, len(pkg.Files)),
		funcByKey: make(map[string]ir.FuncID),
		typeIDs:   make(map[ir.Type]ir.TypeID),
	}
	l.prog.Version = ir.Version
	l.prog.Funcs = append(l.prog.Funcs, ir.Func{Name: "global_init"})

	for _, af := range pkg.Files {
		tf := pkg.Fset.File(af.Pos())
		if tf == nil {
			return nil, errors.New("AST file missing from token.FileSet")
		}
		fid := ir.FileID(len(l.prog.Files))
		l.prog.Files = append(l.prog.Files, ir.File{Path: tf.Name()})
		l.fileIDs[tf] = fid
	}

	for _, af := range pkg.Files {
		for _, decl := range af.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok {
				return nil, fmt.Errorf("unsupported package-level declaration %T", decl)
			}
			if err := l.lowerFuncDecl(fd); err != nil {
				return nil, err
			}
		}
	}

	for i := range suite.Specs {
		if err := l.lowerSpec(&suite.Specs[i]); err != nil {
			return nil, err
		}
	}

	return &CoreDraft{Program: l.prog}, nil
}

type lowerer struct {
	pkg       *frontend.TypedPackage
	prog      ir.Program
	fileIDs   map[*token.File]ir.FileID
	funcByKey map[string]ir.FuncID // Go func name to FuncID, used by spec steps
	// typeIDs holds scalar types only. StructType and InterfaceType hold
	// slices and would panic as map keys.
	typeIDs map[ir.Type]ir.TypeID
}

func (l *lowerer) intern(t ir.Type) ir.TypeID {
	if id, ok := l.typeIDs[t]; ok {
		return id
	}
	id := ir.TypeID(len(l.prog.Types))
	l.prog.Types = append(l.prog.Types, t)
	l.typeIDs[t] = id
	return id
}

func (l *lowerer) lowerType(t types.Type) (ir.TypeID, error) {
	basic, ok := t.(*types.Basic)
	if !ok {
		return 0, fmt.Errorf("unsupported Go type %s", t)
	}
	switch basic.Kind() {
	// int is lowered as int64, assuming a 64 bit target.
	case types.Int, types.Int64:
		return l.intern(ir.IntType{Bits: 64, Signed: true}), nil
	case types.Bool:
		return l.intern(ir.BoolType{}), nil
	default:
		return 0, fmt.Errorf("unsupported Go basic type %s", basic)
	}
}

func (l *lowerer) spanOf(n ast.Node) *ir.Span {
	pos, end := n.Pos(), n.End()
	tf := l.pkg.Fset.File(pos)
	if tf == nil {
		return nil
	}
	fid, ok := l.fileIDs[tf]
	if !ok {
		return nil
	}
	return &ir.Span{
		File:  fid,
		Start: tf.Offset(pos),
		End:   tf.Offset(end),
	}
}

func (l *lowerer) hashFuncDecl(decl *ast.FuncDecl) (string, error) {
	var buf bytes.Buffer
	if err := format.Node(&buf, l.pkg.Fset, decl); err != nil {
		return "", fmt.Errorf("format func %s: %w", decl.Name.Name, err)
	}
	sum := sha256.Sum256(buf.Bytes())
	return hex.EncodeToString(sum[:]), nil
}

func (l *lowerer) lowerFuncDecl(decl *ast.FuncDecl) error {
	name := decl.Name.Name
	if decl.Recv != nil {
		return fmt.Errorf("func %s: method receivers are not supported yet", name)
	}
	if name == "init" {
		return errors.New("package init functions are not supported yet")
	}
	if decl.Body == nil {
		return fmt.Errorf("func %s: bodyless functions are not supported", name)
	}

	obj, ok := l.pkg.Info.Defs[decl.Name].(*types.Func)
	if !ok {
		return fmt.Errorf("func %s: missing type info", name)
	}
	sig := obj.Type().(*types.Signature)
	if sig.TypeParams().Len() > 0 {
		return fmt.Errorf("func %s: type parameters are not supported", name)
	}
	if sig.Variadic() {
		return fmt.Errorf("func %s: variadic parameters are not supported", name)
	}

	fb := l.newFuncBuilder(name, l.spanOf(decl))

	for _, field := range decl.Type.Params.List {
		if len(field.Names) == 0 {
			return fmt.Errorf("func %s: unnamed parameters are not supported yet", name)
		}
		for _, ident := range field.Names {
			v, ok := l.pkg.Info.Defs[ident].(*types.Var)
			if !ok {
				return fmt.Errorf("func %s: missing parameter symbol %s", name, ident.Name)
			}
			locID, err := fb.addLocal(v, l.spanOf(ident))
			if err != nil {
				return err
			}
			fb.fn.Params = append(fb.fn.Params, locID)
		}
	}

	for i := range sig.Results().Len() {
		r := sig.Results().At(i)
		if r.Name() != "" {
			return fmt.Errorf("func %s: named result parameters are not supported yet", name)
		}
		tyID, err := l.lowerType(r.Type())
		if err != nil {
			return fmt.Errorf("func %s result %d: %w", name, i, err)
		}
		fb.fn.Results = append(fb.fn.Results, tyID)
	}

	hash, err := l.hashFuncDecl(decl)
	if err != nil {
		return err
	}
	fb.fn.Hash = hash

	for _, stmt := range decl.Body.List {
		if err := fb.lowerStmt(stmt); err != nil {
			return fmt.Errorf("func %s: %w", name, err)
		}
	}

	fid := ir.FuncID(len(l.prog.Funcs))
	l.prog.Funcs = append(l.prog.Funcs, fb.fn)
	l.funcByKey[name] = fid
	return nil
}

type funcBuilder struct {
	l        *lowerer
	fn       ir.Func
	locals   map[*types.Var]ir.LocalID
	nextStmt ir.StmtID
}

// newFuncBuilder starts slices empty rather than nil so they serialize as []
// and the golden JSON stays stable.
func (l *lowerer) newFuncBuilder(name string, span *ir.Span) *funcBuilder {
	return &funcBuilder{
		l:      l,
		locals: make(map[*types.Var]ir.LocalID),
		fn: ir.Func{
			Name:    name,
			Params:  []ir.LocalID{},
			Results: []ir.TypeID{},
			Locals:  []ir.LocalDecl{},
			Values:  []ir.TypeID{},
			Body:    ir.Block{},
			Span:    span,
		},
	}
}

func (fb *funcBuilder) origin(span *ir.Span) ir.Origin {
	id := fb.nextStmt
	fb.nextStmt++
	return ir.Origin{Stmt: id, Span: span}
}

// specOrigin points a harness statement at the spec field it came from, since
// harness code has no Go source span.
func (fb *funcBuilder) specOrigin(specID, field string) ir.Origin {
	o := fb.origin(nil)
	o.Spec = &ir.SpecPath{Spec: specID, Field: field}
	return o
}

// emitEval appends an Eval of op over args and returns its result value.
func (fb *funcBuilder) emitEval(n ast.Node, op ir.Op, ty ir.TypeID, args ...ir.Operand) ir.Operand {
	dst := fb.allocValue(ty)
	fb.fn.Body = append(fb.fn.Body, ir.Eval{
		Origin: fb.origin(fb.l.spanOf(n)),
		Dst:    dst,
		Op:     op,
		Args:   args,
		Type:   ty,
	})
	return ir.Value{ID: dst}
}

func (fb *funcBuilder) addLocal(v *types.Var, span *ir.Span) (ir.LocalID, error) {
	tyID, err := fb.l.lowerType(v.Type())
	if err != nil {
		return 0, err
	}
	id := ir.LocalID(len(fb.fn.Locals))
	fb.fn.Locals = append(fb.fn.Locals, ir.LocalDecl{
		Name: v.Name(),
		Type: tyID,
		Span: span,
	})
	fb.locals[v] = id
	return id, nil
}

func (fb *funcBuilder) allocValue(ty ir.TypeID) ir.ValueID {
	id := ir.ValueID(len(fb.fn.Values))
	fb.fn.Values = append(fb.fn.Values, ty)
	return id
}

func (fb *funcBuilder) lowerStmt(stmt ast.Stmt) error {
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		for _, inner := range s.List {
			if err := fb.lowerStmt(inner); err != nil {
				return err
			}
		}
		return nil

	case *ast.AssignStmt:
		if s.Tok != token.DEFINE && s.Tok != token.ASSIGN {
			return fmt.Errorf("unsupported assignment operator %s", s.Tok)
		}
		if len(s.Lhs) != len(s.Rhs) {
			return errors.New("multi-value call assignment is not supported yet")
		}

		// Evaluate all RHS expressions into temporaries or constants before writing LHS places.
		rhsOps := make([]ir.Operand, len(s.Rhs))
		for i, rhs := range s.Rhs {
			op, err := fb.evalExpr(rhs)
			if err != nil {
				return err
			}
			rhsOps[i] = op
		}

		stmtSpan := fb.l.spanOf(s)
		for i, lhs := range s.Lhs {
			ident, ok := lhs.(*ast.Ident)
			if !ok {
				return fmt.Errorf("unsupported assignment target %T", lhs)
			}
			if ident.Name == "_" {
				continue
			}

			// Defs holds a Var only for names this := newly declares. Redeclared
			// names and plain = targets resolve through Uses.
			var locID ir.LocalID
			var err error
			if v, ok := fb.l.pkg.Info.Defs[ident].(*types.Var); ok {
				locID, err = fb.addLocal(v, fb.l.spanOf(ident))
			} else {
				locID, err = fb.lookupLocal(ident)
			}
			if err != nil {
				return err
			}

			fb.fn.Body = append(fb.fn.Body, ir.Assign{
				Origin: fb.origin(stmtSpan),
				Dst:    ir.Local{Local: locID},
				Src:    rhsOps[i],
			})
		}
		return nil

	case *ast.ReturnStmt:
		// go/types accepts `return f()` for a multi result f. This rejects it
		// until multi value calls are lowered.
		if len(s.Results) != len(fb.fn.Results) {
			return fmt.Errorf("return arity %d does not match function results %d", len(s.Results), len(fb.fn.Results))
		}
		vals := make([]ir.Operand, len(s.Results))
		for i, resExpr := range s.Results {
			op, err := fb.evalExpr(resExpr)
			if err != nil {
				return err
			}
			vals[i] = op
		}
		fb.fn.Body = append(fb.fn.Body, ir.Return{
			Origin: fb.origin(fb.l.spanOf(s)),
			Vals:   vals,
		})
		return nil

	default:
		return fmt.Errorf("unsupported Go statement %T", stmt)
	}
}

func (fb *funcBuilder) lookupLocal(ident *ast.Ident) (ir.LocalID, error) {
	obj, ok := fb.l.pkg.Info.Uses[ident]
	if !ok {
		return 0, fmt.Errorf("unresolved identifier %s", ident.Name)
	}
	v, ok := obj.(*types.Var)
	if !ok {
		return 0, fmt.Errorf("identifier %s is not a variable", ident.Name)
	}
	locID, ok := fb.locals[v]
	if !ok {
		return 0, fmt.Errorf("non-local variable %s is not supported yet", ident.Name)
	}
	return locID, nil
}

func (fb *funcBuilder) evalExpr(expr ast.Expr) (ir.Operand, error) {
	tv, ok := fb.l.pkg.Info.Types[expr]
	if !ok {
		return nil, fmt.Errorf("missing type info for %T", expr)
	}
	tyID, err := fb.l.lowerType(tv.Type)
	if err != nil {
		return nil, err
	}

	if tv.Value != nil {
		return fb.constOperand(tyID, tv.Value)
	}

	switch e := expr.(type) {
	case *ast.ParenExpr:
		return fb.evalExpr(e.X)

	case *ast.Ident:
		locID, err := fb.lookupLocal(e)
		if err != nil {
			return nil, err
		}
		dst := fb.allocValue(tyID)
		fb.fn.Body = append(fb.fn.Body, ir.Load{
			Origin: fb.origin(fb.l.spanOf(e)),
			Dst:    dst,
			Src:    ir.Local{Local: locID},
		})
		return ir.Value{ID: dst}, nil

	case *ast.BinaryExpr:
		op, err := lowerBinaryOp(e.Op)
		if err != nil {
			return nil, err
		}
		lhs, err := fb.evalExpr(e.X)
		if err != nil {
			return nil, err
		}
		rhs, err := fb.evalExpr(e.Y)
		if err != nil {
			return nil, err
		}
		return fb.emitEval(e, op, tyID, lhs, rhs), nil

	case *ast.UnaryExpr:
		if e.Op == token.ADD {
			return fb.evalExpr(e.X)
		}
		op, err := lowerUnaryOp(e.Op)
		if err != nil {
			return nil, err
		}
		arg, err := fb.evalExpr(e.X)
		if err != nil {
			return nil, err
		}
		return fb.emitEval(e, op, tyID, arg), nil

	default:
		return nil, fmt.Errorf("unsupported Go expression %T", expr)
	}
}

func (fb *funcBuilder) constOperand(tyID ir.TypeID, val constant.Value) (ir.Operand, error) {
	switch fb.l.prog.Types[tyID].(type) {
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
	case ir.BoolType:
		if val.Kind() != constant.Bool {
			return nil, fmt.Errorf("non-bool constant %s", val)
		}
		return ir.Const{Type: tyID, Bool: constant.BoolVal(val)}, nil
	default:
		return nil, fmt.Errorf("unsupported constant type ID %d", tyID)
	}
}

func lowerBinaryOp(tok token.Token) (ir.Op, error) {
	switch tok {
	case token.ADD:
		return ir.OpAdd, nil
	case token.SUB:
		return ir.OpSub, nil
	case token.MUL:
		return ir.OpMul, nil
	case token.EQL:
		return ir.OpEq, nil
	case token.NEQ:
		return ir.OpNe, nil
	case token.LSS:
		return ir.OpLt, nil
	case token.LEQ:
		return ir.OpLe, nil
	case token.GTR:
		return ir.OpGt, nil
	case token.GEQ:
		return ir.OpGe, nil
	default:
		return "", fmt.Errorf("unsupported binary operator %s", tok)
	}
}

func lowerUnaryOp(tok token.Token) (ir.Op, error) {
	switch tok {
	case token.SUB:
		return ir.OpNeg, nil
	case token.NOT:
		return ir.OpNot, nil
	default:
		return "", fmt.Errorf("unsupported unary operator %s", tok)
	}
}

func (l *lowerer) lowerSpec(spec *frontend.VerificationSpec) error {
	if spec.ID == "" {
		return errors.New("verification spec missing id")
	}
	if len(spec.SMTDefs) > 0 {
		return fmt.Errorf("spec %s: smt_defs are not supported yet", spec.ID)
	}
	if len(spec.Decls) > 0 {
		return fmt.Errorf("spec %s: decls are not supported yet", spec.ID)
	}
	if len(spec.Preconditions) > 0 {
		return fmt.Errorf("spec %s: preconditions are not supported yet", spec.ID)
	}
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

	fb := l.newFuncBuilder(spec.ID, nil)

	// binds is shared by every postcondition Raw and never mutated after the steps loop.
	var binds []ir.Bind
	bound := make(map[string]bool)

	for i, step := range spec.Steps {
		if err := validateSupportedStep(spec.ID, i, &step); err != nil {
			return err
		}
		calleeID, ok := l.funcByKey[step.Call]
		if !ok {
			return fmt.Errorf("spec %s steps[%d]: unknown function %q", spec.ID, i, step.Call)
		}
		calleeFn := &l.prog.Funcs[calleeID]
		if len(calleeFn.Params) != 0 {
			return fmt.Errorf("spec %s steps[%d]: function %q expects %d args", spec.ID, i, step.Call, len(calleeFn.Params))
		}
		if len(step.Returns) != 0 && len(step.Returns) != len(calleeFn.Results) {
			return fmt.Errorf("spec %s steps[%d]: returns count %d does not match %q result count %d",
				spec.ID, i, len(step.Returns), step.Call, len(calleeFn.Results))
		}

		dsts := make([]ir.ValueID, len(calleeFn.Results))
		for rIdx, resTy := range calleeFn.Results {
			v := fb.allocValue(resTy)
			dsts[rIdx] = v
			if rIdx < len(step.Returns) {
				rName := step.Returns[rIdx]
				if rName != "" && rName != "_" {
					if bound[rName] {
						return fmt.Errorf("spec %s steps[%d]: duplicate return binding %q", spec.ID, i, rName)
					}
					bound[rName] = true
					binds = append(binds, ir.Bind{Name: "post_" + rName, Val: ir.Value{ID: v}})
				}
			}
		}

		fb.fn.Body = append(fb.fn.Body, ir.Call{
			Origin: fb.specOrigin(spec.ID, fmt.Sprintf("steps[%d]", i)),
			Dsts:   dsts,
			Callee: ir.Callee{Kind: ir.CalleeFunc, Func: calleeID},
			Args:   []ir.Operand{},
		})
	}

	// Serialize as [] rather than null, matching the golden JSON.
	if binds == nil {
		binds = []ir.Bind{}
	}
	boolTy := l.intern(ir.BoolType{})
	for j, post := range spec.Postconditions {
		if strings.TrimSpace(post) == "" {
			return fmt.Errorf("spec %s postconditions[%d]: empty postcondition", spec.ID, j)
		}
		field := fmt.Sprintf("postconditions[%d]", j)
		rawDst := fb.allocValue(boolTy)
		fb.fn.Body = append(fb.fn.Body,
			ir.Raw{
				Origin: fb.specOrigin(spec.ID, field),
				Dst:    rawDst,
				Text:   post,
				Binds:  binds,
			},
			ir.Assert{
				Origin: fb.specOrigin(spec.ID, field),
				Cond:   ir.Value{ID: rawDst},
			},
		)
	}

	harnessFuncID := ir.FuncID(len(l.prog.Funcs))
	l.prog.Funcs = append(l.prog.Funcs, fb.fn)
	l.prog.Specs = append(l.prog.Specs, ir.Spec{
		ID:          spec.ID,
		Description: spec.Description,
		Harness:     harnessFuncID,
		Expect:      expect,
		CheckSafety: checkSafety,
		SkipInit:    spec.SkipInit,
		LoopFuel:    loopFuel,
	})
	return nil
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
	case st.Receiver != "":
		return fmt.Errorf("spec %s steps[%d]: receiver calls are not supported yet", specID, idx)
	case len(st.Args) > 0:
		return fmt.Errorf("spec %s steps[%d]: step args are not supported yet", specID, idx)
	case st.Call == "":
		return fmt.Errorf("spec %s steps[%d]: missing call target", specID, idx)
	default:
		return nil
	}
}
