// Package lower lowers Go functions and suite specs into an ir.Program.
// Specs become harness functions with assume and assert statements.
package lower

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/format"
	"go/token"
	"go/types"
	"regexp"
	"slices"

	"github.com/notJoon/tminus/internal/call_closure"
	"github.com/notJoon/tminus/internal/eval_order"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
)

// Selection is the immutable reachability and analysis closure computed before IR emission.
type Selection = call_closure.Closure

// Select computes the reachability and analysis closure for a validated suite.
func Select(pkg *frontend.TypedPackage, suite *spec.Suite) (Selection, error) {
	return call_closure.Build(pkg, suite)
}

// Lower translates a type-checked Go package and verification suite into an unchecked ir.Program.
func Lower(pkg *frontend.TypedPackage, suite *spec.Suite) (*ir.Program, error) {
	if pkg == nil {
		return nil, errors.New("nil TypedPackage")
	}
	if suite == nil {
		return nil, errors.New("nil Suite")
	}
	suite, err := suite.Validate()
	if err != nil {
		return nil, err
	}
	selection, err := call_closure.Build(pkg, suite)
	if err != nil {
		return nil, err
	}
	return LowerSelected(pkg, suite, selection)
}

// FuncMode selects how LowerFunc lowers a single function declaration.
type FuncMode = call_closure.Mode

const (
	ModeFunction      = call_closure.ModeFunction      // lower a declaration without constraining inputs
	ModeGoProof       = call_closure.ModeGoProof       // lower a VerifyXxx Go proof function
	ModeScan          = call_closure.ModeScan          // generate a symbolic safety-scan entry
	ModeGoProofCallee = call_closure.ModeGoProofCallee // check a production function under Go proof call rules
)

// LowerFunc lowers a single declaration and its dependencies according to mode,
// isolating it from unsupported siblings in the same package.
func LowerFunc(pkg *frontend.TypedPackage, f *types.Func, mode FuncMode) (*ir.Program, error) {
	if pkg == nil {
		return nil, errors.New("nil TypedPackage")
	}
	if f == nil {
		return nil, errors.New("nil Func")
	}
	switch mode {
	case ModeGoProof, ModeScan:
		if err := checkInputs(pkg.Fset, f); err != nil {
			return nil, err
		}
	case ModeFunction, ModeGoProofCallee:
	default:
		return nil, fmt.Errorf("invalid FuncMode %d", mode)
	}
	suite := spec.Suite{Specs: []spec.Case{{ID: frontend.FuncName(f)}}}
	sel, err := call_closure.BuildRoot(pkg, &suite, f, mode)
	if err != nil {
		return nil, err
	}
	return LowerSelected(pkg, &spec.Suite{}, sel)
}

var errorLocationPrefix = regexp.MustCompile(`^(?:func [^:]+: )?.*?\.(?:go|gno):[0-9]+:[0-9]+: `)

// ErrorReason returns err's message with any leading function/source-location prefix stripped,
// suitable for grouping lowering diagnostics across files and functions.
func ErrorReason(err error) string {
	if err == nil {
		return ""
	}
	return errorLocationPrefix.ReplaceAllString(err.Error(), "")
}

// LowerSelected translates the declarations selected for a validated suite.
func LowerSelected(pkg *frontend.TypedPackage, suite *spec.Suite, selection Selection) (*ir.Program, error) {
	if pkg == nil {
		return nil, errors.New("nil TypedPackage")
	}
	if suite == nil {
		return nil, errors.New("nil Suite")
	}
	l := &lowerer{
		sel: selection,
		pkg: pkg,
		prog: ir.Program{
			Version:         ir.Version,
			ContractTargets: selection.ContractTargets(),
			Funcs:           []ir.Func{{Name: "global_init"}},
		},
		types:       newTypeTable(pkg, selection),
		fileIDs:     make(map[*token.File]ir.FileID, len(pkg.Files)),
		funcIDs:     make(map[*types.Func]ir.FuncID),
		dispatchIDs: make(map[dispatchKey]ir.FuncID),
	}

	for _, af := range pkg.Files {
		tf := pkg.Fset.File(af.Pos())
		if tf == nil {
			return nil, errors.New("AST file missing from token.FileSet")
		}
		fid := ir.FileID(len(l.prog.Files))
		l.prog.Files = append(l.prog.Files, ir.File{Path: tf.Name()})
		l.fileIDs[tf] = fid
	}

	for _, obj := range selection.Decls {
		if f, ok := obj.(*types.Func); ok {
			l.funcIDs[f] = ir.FuncID(len(l.funcIDs) + 1)
		}
	}
	for _, obj := range selection.Decls {
		switch d := obj.(type) {
		case *types.Func:
			if ctx := selection.Context(obj); ctx != nil {
				l.pkg = ctx
			}
			if err := l.lowerFuncDecl(selection.Node(obj).(*ast.FuncDecl), selection.HasBody(obj)); err != nil {
				return nil, err
			}
			l.pkg = pkg
		case *types.TypeName:
			if _, err := l.types.lower(d.Type()); err != nil {
				return nil, fmt.Errorf("%s: type %s: %w", l.posOf(d.Pos()), d.Name(), err)
			}
		case *types.Var:
			return nil, fmt.Errorf("%s: package variable %s is not supported yet", l.posOf(d.Pos()), d.Name())
		}
	}

	l.prog.Funcs = append(l.prog.Funcs, l.dispatchers...)
	specs := selection.Specs()
	for i := range suite.Specs {
		if err := l.lowerSpec(&suite.Specs[i], suite.SMTDefs, specs[i]); err != nil {
			return nil, err
		}
	}
	if err := l.types.finishInterfaces(); err != nil {
		return nil, err
	}
	if f := selection.Root(); selection.RootMode() == ModeScan {
		if err := l.addScanHarness(f, selection.Node(f).(*ast.FuncDecl)); err != nil {
			return nil, err
		}
	}
	l.prog.Types = l.types.list
	l.prog.TypeLabels = l.types.labels
	return &l.prog, nil
}

func (l *lowerer) isGoProofRoot(f *types.Func) bool {
	return l.sel.RootMode() == ModeGoProof && f == l.sel.Root()
}

// lowerer translates a read-only Selection into an ir.Program.
type lowerer struct {
	sel         Selection
	pkg         *frontend.TypedPackage
	prog        ir.Program
	types       typeTable
	fileIDs     map[*token.File]ir.FileID
	funcIDs     map[*types.Func]ir.FuncID
	dispatchIDs map[dispatchKey]ir.FuncID
	dispatchers []ir.Func
}

func (l *lowerer) pos(n ast.Node) token.Position    { return l.posOf(n.Pos()) }
func (l *lowerer) posOf(p token.Pos) token.Position { return l.pkg.Fset.PositionFor(p, false) }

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
	start := tf.PositionFor(pos, false)
	return &ir.Span{
		Line:  start.Line,
		Col:   start.Column,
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

func (l *lowerer) lowerFuncDecl(decl *ast.FuncDecl, body bool) error {
	name := decl.Name.Name
	if name == "init" {
		return fmt.Errorf("%s: package init functions are not supported yet", l.pos(decl))
	}
	if body && decl.Body == nil {
		return fmt.Errorf("%s: func %s: bodyless functions are not supported", l.pos(decl), name)
	}

	obj, ok := l.pkg.Info.Defs[decl.Name].(*types.Func)
	if !ok {
		return fmt.Errorf("%s: func %s: missing type info", l.pos(decl), name)
	}
	name = call_closure.CallName(l.pkg, obj)
	sig := obj.Type().(*types.Signature)
	if sig.Variadic() {
		return fmt.Errorf("%s: func %s: variadic parameter requires packing arguments into a callee slice (#8)", l.pos(decl), name)
	}

	fb := &funcBuilder{
		irBuilder:   l.newIRBuilder(name, l.spanOf(decl)),
		locals:      make(map[*types.Var]ir.LocalID),
		labels:      make(map[string]ir.LabelID),
		resultTypes: sig.Results(),
	}
	fb.fn.Contract = l.sel.ContractID(obj.Origin())
	if body {
		fb.order = eval_order.New(l.pkg, l.sel.Worlds(), decl.Body)
	}

	fields := decl.Type.Params.List
	if recv := sig.Recv(); recv != nil {
		base := recv.Type()
		ptr, isPtr := base.(*types.Pointer)
		if isPtr {
			base = ptr.Elem()
		}
		id, err := l.types.lower(base)
		if err != nil {
			return fmt.Errorf("%s: %w", l.pos(decl.Recv), err)
		}
		if !l.types.addMethod(id, ir.FuncID(len(l.prog.Funcs))) {
			return fmt.Errorf("%s: expected named receiver", l.pos(decl.Recv))
		}
		fb.fn.Recv = &ir.Receiver{Type: id, Ptr: isPtr}
		fields = append(slices.Clone(decl.Recv.List), fields...)
	}
	for _, field := range fields {
		if len(field.Names) == 0 {
			ty, err := l.types.lower(l.pkg.Info.TypeOf(field.Type))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(field), err)
			}
			fb.fn.Params = append(fb.fn.Params, fb.addLocalDecl("", ty, nil))
			continue
		}
		for _, ident := range field.Names {
			v, ok := l.pkg.Info.Defs[ident].(*types.Var)
			if !ok {
				return fmt.Errorf("%s: func %s: missing parameter symbol %s", l.pos(ident), name, ident.Name)
			}
			locID, err := fb.addLocal(v, l.spanOf(ident))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(ident), err)
			}
			fb.fn.Params = append(fb.fn.Params, locID)
		}
	}

	for i := range sig.Results().Len() {
		r := sig.Results().At(i)
		if r.Name() != "" {
			loc, err := fb.addLocal(r, l.spanOf(decl.Type.Results))
			if err != nil {
				return fmt.Errorf("%s: %w", l.pos(decl), err)
			}
			fb.results = append(fb.results, loc)
		}
		tyID, err := l.types.lower(r.Type())
		if err != nil {
			return fmt.Errorf("%s: func %s result %d: %w", l.pos(decl), name, i, err)
		}
		fb.fn.Results = append(fb.fn.Results, tyID)
	}

	if !body {
		l.prog.Funcs = append(l.prog.Funcs, fb.fn)
		return nil
	}
	hash, err := l.hashFuncDecl(decl)
	if err != nil {
		return err
	}
	fb.fn.Hash = hash

	if l.isGoProofRoot(obj) {
		spec := harnessSpec(frontend.FuncName(obj), l.funcIDs[obj])
		if err := fb.lowerGoProof(decl, &spec); err != nil {
			return err
		}
		l.prog.Specs = append(l.prog.Specs, spec)
		l.prog.Funcs = append(l.prog.Funcs, fb.fn)
		return nil
	}
	for _, stmt := range decl.Body.List {
		if err := fb.lowerStmt(stmt); err != nil {
			return fmt.Errorf("func %s: %w", name, err)
		}
	}
	fb.emitDefers(decl.Body)
	l.prog.Funcs = append(l.prog.Funcs, fb.fn)
	return nil
}

// irBuilder emits IR statements, values, and local declarations for one IR function.
// Shared by Go functions, synthetic interface dispatchers, and spec harnesses.
type irBuilder struct {
	l        *lowerer
	fn       ir.Func
	nextStmt ir.StmtID
}

// newIRBuilder starts slices empty rather than nil so they serialize as []
// and the golden JSON stays stable.
func (l *lowerer) newIRBuilder(name string, span *ir.Span) irBuilder {
	return irBuilder{
		l: l,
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

func (b *irBuilder) origin(span *ir.Span) ir.Origin {
	id := b.nextStmt
	b.nextStmt++
	return ir.Origin{Stmt: id, Span: span}
}

func (b *irBuilder) at(n ast.Node) ir.Origin { return b.origin(b.l.spanOf(n)) }
func (b *irBuilder) emit(stmts ...ir.Stmt)   { b.fn.Body = append(b.fn.Body, stmts...) }

func (b *irBuilder) emitEval(n ast.Node, op ir.Op, ty ir.TypeID, args ...ir.Operand) ir.Operand {
	dst := b.allocValue(ty)
	b.emit(ir.Eval{Origin: b.at(n), Dst: dst, Op: op, Args: args, Type: ty})
	return ir.Value{ID: dst}
}

func (b *irBuilder) emitIf(n ast.Node, c ir.Operand, then, els ir.Block) {
	b.emit(ir.If{Origin: b.at(n), Cond: c, Then: then, Else: els})
}

func (b *irBuilder) capture(lower func() error) (ir.Block, error) {
	outer := b.fn.Body
	b.fn.Body = nil
	err := lower()
	block := b.fn.Body
	b.fn.Body = outer
	return block, err
}

func (b *irBuilder) shortCircuit(n ast.Node, left ir.Operand, or bool, right func() (ir.Operand, error)) (ir.Operand, error) {
	ty := b.l.types.boolType()
	tmp := b.tempLocal(ty)
	assign := func(v ir.Operand) ir.Assign { return ir.Assign{Origin: b.at(n), Dst: tmp, Src: v} }
	rhs, err := b.capture(func() error {
		v, err := right()
		if err == nil {
			b.emit(assign(v))
		}
		return err
	})
	if err != nil {
		return nil, err
	}
	fixed := ir.Block{assign(ir.Const{Type: ty, Bool: or})}
	if or {
		b.emitIf(n, left, fixed, rhs)
	} else {
		b.emitIf(n, left, rhs, fixed)
	}
	return b.load(n, ty, tmp), nil
}

func (b *irBuilder) loadAt(o ir.Origin, ty ir.TypeID, src ir.Place) ir.Value {
	dst := b.allocValue(ty)
	b.emit(ir.Load{Origin: o, Dst: dst, Src: src})
	return ir.Value{ID: dst}
}

func (b *irBuilder) load(n ast.Node, ty ir.TypeID, src ir.Place) ir.Operand {
	return b.loadAt(b.at(n), ty, src)
}

func (b *irBuilder) trap(n ast.Node, k ir.TrapKind, op ir.Op, lhs, rhs ir.Operand) {
	b.trapAt(b.at(n), k, op, lhs, rhs)
}

func (b *irBuilder) trapAt(o ir.Origin, k ir.TrapKind, op ir.Op, lhs, rhs ir.Operand) {
	ty := b.l.types.boolType()
	dst := b.allocValue(ty)
	b.emit(ir.Eval{Origin: o, Dst: dst, Op: op, Type: ty, Args: []ir.Operand{lhs, rhs}})
	trap := b.origin(o.Span)
	trap.Spec = o.Spec
	b.emit(ir.Trap{Origin: trap, Kind: k, Cond: ir.Value{ID: dst}})
}

func (b *irBuilder) nilTrap(n ast.Node, p ir.Operand) {
	b.trap(n, ir.TrapNilDeref, ir.OpEq, p, ir.Const{Type: b.operandType(p)})
}

func (b *irBuilder) addLocalDecl(name string, tyID ir.TypeID, span *ir.Span) ir.LocalID {
	id := ir.LocalID(len(b.fn.Locals))
	b.fn.Locals = append(b.fn.Locals, ir.LocalDecl{Name: name, Type: tyID, Span: span})
	return id
}

func (b *irBuilder) tempLocal(tyID ir.TypeID) ir.Local {
	return ir.Local{Local: b.addLocalDecl("", tyID, nil)}
}

func (b *irBuilder) allocValue(ty ir.TypeID) ir.ValueID {
	id := ir.ValueID(len(b.fn.Values))
	b.fn.Values = append(b.fn.Values, ty)
	return id
}

func (b *irBuilder) operandType(v ir.Operand) ir.TypeID {
	if c, ok := v.(ir.Const); ok {
		return c.Type
	}
	return b.fn.Values[v.(ir.Value).ID]
}

// funcBuilder lowers one Go source function body into IR.
type funcBuilder struct {
	irBuilder
	harness, claimed bool
	order            *eval_order.Analyzer
	locals           map[*types.Var]ir.LocalID
	labels           map[string]ir.LabelID
	results          []ir.LocalID
	resultTypes      *types.Tuple
	defers           []ir.Unwind
	epilogue         *ir.LabelID
	inLoop           bool
	breakTo          breakTo
}

func (fb *funcBuilder) addLocal(v *types.Var, span *ir.Span) (ir.LocalID, error) {
	tyID, err := fb.l.types.lower(v.Type())
	if err != nil {
		return 0, err
	}
	id := fb.addLocalDecl(v.Name(), tyID, span)
	fb.locals[v] = id
	return id, nil
}

func (fb *funcBuilder) lookupLocal(ident *ast.Ident) (ir.LocalID, error) {
	obj, ok := fb.l.pkg.Info.Uses[ident]
	if !ok {
		return 0, fmt.Errorf("%s: unresolved identifier %s", fb.l.pos(ident), ident.Name)
	}
	v, ok := obj.(*types.Var)
	if !ok {
		return 0, fmt.Errorf("%s: identifier %s is not a variable", fb.l.pos(ident), ident.Name)
	}
	locID, ok := fb.locals[v]
	if !ok {
		return 0, fmt.Errorf("%s: non-local variable %s is not supported yet", fb.l.pos(ident), ident.Name)
	}
	return locID, nil
}
