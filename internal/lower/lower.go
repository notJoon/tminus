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
	"slices"

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/evalorder"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
)

// Suite translates a type-checked Go package and verification suite into an unchecked ir.Program.
func Suite(pkg *frontend.Package, suite *spec.Suite) (*ir.Program, error) {
	if pkg == nil {
		return nil, errors.New("nil Package")
	}
	if suite == nil {
		return nil, errors.New("nil Suite")
	}
	suite, err := suite.Validate()
	if err != nil {
		return nil, err
	}
	sel, err := callclosure.Build(pkg, suite)
	if err != nil {
		return nil, err
	}
	return lowerSelected(pkg, suite, sel, nil, ModeFunction)
}

// FuncMode selects how Func lowers a single function declaration.
type FuncMode int

const (
	ModeFunction      FuncMode = iota // lower a declaration without constraining inputs
	ModeGoProof                       // lower a VerifyXxx Go proof function
	ModeScan                          // generate a symbolic safety-scan entry
	ModeGoProofCallee                 // check a production function under Go proof call rules
)

// Func lowers a single declaration and its dependencies according to mode,
// isolating it from unsupported siblings in the same package.
func Func(pkg *frontend.Package, f *types.Func, mode FuncMode) (*ir.Program, error) {
	if pkg == nil {
		return nil, errors.New("nil Package")
	}
	if f == nil {
		return nil, errors.New("nil Func")
	}
	switch mode {
	case ModeGoProof, ModeScan:
		if err := checkInputs(pkg.Fset, f, mode); err != nil {
			return nil, err
		}
	case ModeFunction, ModeGoProofCallee:
	default:
		return nil, fmt.Errorf("invalid FuncMode %d", mode)
	}
	sel, err := callclosure.BuildFunc(pkg, f, mode == ModeGoProof)
	if err != nil {
		return nil, err
	}
	return lowerSelected(pkg, &spec.Suite{}, sel, f, mode)
}

func lowerSelected(pkg *frontend.Package, suite *spec.Suite, sel callclosure.Closure, root *types.Func, mode FuncMode) (*ir.Program, error) {
	l := &lowerer{
		sel:  sel,
		root: root,
		mode: mode,
		pkg:  pkg,
		prog: ir.Program{
			Version:         ir.Version,
			ContractTargets: sel.ContractTargets(),
			Funcs:           []ir.Func{{Name: "global_init"}},
		},
		types:       newTypeTable(pkg, sel),
		fileIDs:     make(map[*token.File]ir.FileID, len(pkg.Files)),
		funcIDs:     make(map[*types.Func]ir.FuncID),
		globalIDs:   make(map[*types.Var]ir.GlobalID),
		dispatchIDs: make(map[dispatchKey]ir.FuncID),
	}

	if err := l.registerFiles(); err != nil {
		return nil, err
	}
	if decl, ok := sel.Node(root).(*ast.FuncDecl); mode == ModeGoProof && ok && decl.Body != nil {
		l.premises = l.premiseDependencies(decl)
	}
	if err := l.lowerDecls(); err != nil {
		return nil, err
	}

	l.prog.Funcs = append(l.prog.Funcs, l.dispatchers...)
	specs := sel.Specs()
	for i := range suite.Specs {
		if err := l.lowerSpec(&suite.Specs[i], suite.SMTDefs, specs[i]); err != nil {
			return nil, err
		}
	}
	if err := l.types.finishInterfaces(); err != nil {
		return nil, err
	}
	if l.mode == ModeScan {
		if err := l.addScanHarness(l.root, sel.Node(l.root).(*ast.FuncDecl)); err != nil {
			return nil, err
		}
	}
	l.prog.Types = l.types.list
	l.prog.TypeLabels = l.types.labels
	return &l.prog, nil
}

func (l *lowerer) registerFiles() error {
	for _, af := range l.pkg.Files {
		tf := l.pkg.Fset.File(af.Pos())
		if tf == nil {
			return errors.New("AST file missing from token.FileSet")
		}
		fid := ir.FileID(len(l.prog.Files))
		l.prog.Files = append(l.prog.Files, ir.File{Path: tf.Name()})
		l.fileIDs[tf] = fid
	}
	return nil
}

func (l *lowerer) lowerDecls() error {
	pkg, sel := l.pkg, l.sel
	for _, obj := range sel.Decls {
		switch d := obj.(type) {
		case *types.Func:
			l.funcIDs[d] = ir.FuncID(len(l.funcIDs) + 1)
		case *types.Var:
			if d.Name() != "_" {
				l.globalIDs[d] = ir.GlobalID(len(l.globalIDs))
			}
		}
	}
	for _, obj := range sel.Decls {
		switch d := obj.(type) {
		case *types.Func:
			if ctx := sel.Context(obj); ctx != nil {
				l.pkg = ctx
			}
			if err := l.lowerFuncDecl(sel.Node(obj).(*ast.FuncDecl), sel.HasBody(obj)); err != nil {
				return sel.WithCallPath(d, err)
			}
			l.pkg = pkg
		case *types.TypeName:
			if _, err := l.types.lower(d.Type()); err != nil {
				return fmt.Errorf("%s: type %s: %w", l.posOf(d.Pos()), d.Name(), err)
			}
		case *types.Var:
			if d.Name() == "_" {
				continue
			}
			if ctx := sel.Context(obj); ctx != nil {
				l.pkg = ctx
			}
			if l.mode == ModeScan && isMutableGlobal(l.pkg, d) {
				pos := l.posOf(d.Pos())
				l.pkg = pkg
				return fmt.Errorf("%s: mutable package variable %s is not supported in scan; write a VerifyXxx Go harness", pos, d.Name())
			}
			ty, err := l.types.lower(d.Type())
			if err != nil {
				l.pkg = pkg
				return fmt.Errorf("%s: package variable %s: %w", l.posOf(d.Pos()), d.Name(), err)
			}
			name := d.Name()
			if d.Pkg() != nil && d.Pkg() != pkg.Pkg {
				name = d.Pkg().Path() + "." + name
			}
			var span ir.Span
			if s := l.spanOfPos(d.Pos()); s != nil {
				span = *s
			}
			l.prog.Globals = append(l.prog.Globals, ir.GlobalDecl{
				Name: name,
				Type: ty,
				Span: span,
			})
			l.pkg = pkg
		}
	}
	if l.mode == ModeScan || l.mode == ModeGoProof {
		if err := l.checkGlobalPointerOverlap(); err != nil {
			return err
		}
	}
	return l.lowerGlobalInit()
}

func (l *lowerer) checkGlobalPointerOverlap() error {
	if l.root == nil || len(l.globalIDs) == 0 {
		return nil
	}
	name := frontend.FuncName(l.root)
	for _, p := range frontend.RecvAndParams(l.root) {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		ptr, ok := p.Type().Underlying().(*types.Pointer)
		if !ok {
			continue
		}
		pos := l.posOf(p.Pos())
		for g := range l.globalIDs {
			if types.Identical(ptr.Elem(), g.Type()) {
				continue
			}
			if typeContainsElem(g.Type(), ptr.Elem()) || typeContainsElem(ptr.Elem(), g.Type()) {
				return fmt.Errorf("func %s: %s: symbolic pointer input %s (%s) may overlap package variable %s (%s)", name, pos, p.Name(), p.Type(), g.Name(), g.Type())
			}
		}
	}
	return nil
}

// isMutableGlobal reports whether a package variable may be modified after package
// initialization (exported vars, assigned/addressed vars, or escaped slice globals).
func isMutableGlobal(pkg *frontend.Package, v *types.Var) bool {
	if v.Exported() {
		return true
	}
	info := pkg.Info
	_, isSlice := v.Type().Underlying().(*types.Slice)
	mutable := false
	isRootVar := func(e ast.Expr) bool {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return info.Uses[x] == v
			case *ast.SelectorExpr:
				if info.Selections[x] == nil {
					return info.Uses[x.Sel] == v
				}
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			default:
				return false
			}
		}
	}
	for _, file := range pkg.Files {
		ast.Inspect(file, func(n ast.Node) bool {
			if mutable {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range x.Lhs {
					if isRootVar(lhs) {
						mutable = true
						return false
					}
				}
			case *ast.IncDecStmt:
				if isRootVar(x.X) {
					mutable = true
					return false
				}
			case *ast.RangeStmt:
				if (x.Key != nil && isRootVar(x.Key)) || (x.Value != nil && isRootVar(x.Value)) {
					mutable = true
					return false
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND && isRootVar(x.X) {
					mutable = true
					return false
				}
			case *ast.SelectorExpr:
				if info.Selections[x] != nil && isRootVar(x.X) {
					if addr, _ := frontend.RecvMode(info, x); addr {
						mutable = true
						return false
					}
				}
			case *ast.CallExpr:
				if isSlice {
					name := frontend.BuiltinName(info, x.Fun)
					if name == "len" || name == "cap" {
						return false
					}
					for _, arg := range x.Args {
						if isRootVar(arg) {
							mutable = true
							return false
						}
					}
				}
			case *ast.IndexExpr:
				if isSlice && isRootVar(x.X) {
					// Read-only indexing of a slice global; inspect index only.
					ast.Inspect(x.Index, func(sub ast.Node) bool {
						if id, ok := sub.(*ast.Ident); ok && info.Uses[id] == v {
							mutable = true
							return false
						}
						return true
					})
					return false
				}
			case *ast.Ident:
				if isSlice && info.Uses[x] == v {
					mutable = true
					return false
				}
			}
			return true
		})
		if mutable {
			return true
		}
	}
	return false
}

func (l *lowerer) lowerGlobalInit() error {
	if len(l.sel.InitOrder) == 0 {
		return nil
	}
	pkg := l.pkg
	b := funcBuilder{
		irBuilder: l.newIRBuilder("global_init", nil),
		locals:    make(map[*types.Var]ir.LocalID),
	}
	for _, init := range l.sel.InitOrder {
		if len(init.Lhs) == 0 {
			continue
		}
		if ctx := l.sel.Context(init.Lhs[0]); ctx != nil {
			l.pkg = ctx
		}
		b.order = evalorder.New(l.pkg, &l.types.worlds, &ast.BlockStmt{List: []ast.Stmt{&ast.ExprStmt{X: init.Rhs}}})
		vals, err := b.exprList([]ast.Expr{init.Rhs})
		if err != nil {
			l.pkg = pkg
			return err
		}
		if len(vals) != len(init.Lhs) {
			l.pkg = pkg
			return fmt.Errorf("%s: initializer arity mismatch", l.pos(init.Rhs))
		}
		for i, v := range init.Lhs {
			if gid, ok := l.globalIDs[v]; ok {
				val, err := b.coerceAt(init.Rhs, vals[i], v.Type())
				if err != nil {
					l.pkg = pkg
					return err
				}
				b.emit(ir.Assign{Origin: b.at(init.Rhs), Dst: ir.Global{Global: gid}, Src: val})
			}
		}
		l.pkg = pkg
	}
	l.prog.Funcs[0] = b.fn
	return nil
}

func (l *lowerer) isGoProofRoot(f *types.Func) bool {
	return l.mode == ModeGoProof && f == l.root
}

// lowerer translates a read-only callclosure.Closure into an ir.Program.
type lowerer struct {
	premises    map[*types.Func]bool
	root        *types.Func
	mode        FuncMode
	sel         callclosure.Closure
	pkg         *frontend.Package
	prog        ir.Program
	types       typeTable
	fileIDs     map[*token.File]ir.FileID
	funcIDs     map[*types.Func]ir.FuncID
	globalIDs   map[*types.Var]ir.GlobalID
	dispatchIDs map[dispatchKey]ir.FuncID
	dispatchers []ir.Func
}

func (l *lowerer) pos(n ast.Node) token.Position    { return l.posOf(n.Pos()) }
func (l *lowerer) posOf(p token.Pos) token.Position { return l.pkg.Fset.PositionFor(p, false) }

func (l *lowerer) spanOf(n ast.Node) *ir.Span {
	return l.spanOfRange(n.Pos(), n.End())
}

func (l *lowerer) spanOfPos(pos token.Pos) *ir.Span {
	return l.spanOfRange(pos, pos)
}

func (l *lowerer) spanOfRange(pos, end token.Pos) *ir.Span {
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
	name = l.pkg.CallName(obj)
	sig := obj.Type().(*types.Signature)
	if sig.Variadic() {
		return fmt.Errorf("%s: func %s: variadic parameter requires packing arguments into a callee slice (#8)", l.pos(decl), name)
	}

	fb := &funcBuilder{
		irBuilder:   l.newIRBuilder(name, l.spanOf(decl)),
		locals:      make(map[*types.Var]ir.LocalID),
		labels:      make(map[string]ir.LabelID),
		jumpTargets: make(map[ir.LabelID]bool),
		resultTypes: sig.Results(),
	}
	fb.allowUnsupported = l.mode == ModeGoProof && !l.isGoProofRoot(obj) && !l.premises[obj]
	fb.fn.Contract = l.sel.ContractID(obj.Origin())
	if body {
		fb.order = evalorder.New(l.pkg, &l.types.worlds, decl.Body)
	}

	if err := l.lowerFuncParams(fb, decl, sig, name); err != nil {
		return err
	}
	if err := l.lowerFuncResults(fb, decl, sig, name); err != nil {
		return err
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
		irSpec := harnessSpec(frontend.FuncName(obj), l.funcIDs[obj])
		if err := fb.lowerGoProof(decl, &irSpec); err != nil {
			return err
		}
		l.prog.Specs = append(l.prog.Specs, irSpec)
		l.prog.Funcs = append(l.prog.Funcs, fb.fn)
		return nil
	}
	if err := fb.lowerStmt(decl.Body); err != nil {
		return fmt.Errorf("func %s: %w", name, err)
	}
	fb.emitDefers(decl.Body)
	l.prog.Funcs = append(l.prog.Funcs, fb.fn)
	return nil
}

func (l *lowerer) lowerFuncParams(fb *funcBuilder, decl *ast.FuncDecl, sig *types.Signature, name string) error {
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
	return nil
}

func (l *lowerer) lowerFuncResults(fb *funcBuilder, decl *ast.FuncDecl, sig *types.Signature, name string) error {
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
	return nil
}

// irBuilder emits IR statements, values, and local declarations for one IR function.
// Shared by Go functions, synthetic interface dispatchers, and spec harnesses.
type irBuilder struct {
	l           *lowerer
	fn          ir.Func
	nextStmt    ir.StmtID
	unreachable bool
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
	block, _, err := b.captureBranch(lower)
	return block, err
}

func (b *irBuilder) captureBranch(lower func() error) (ir.Block, bool, error) {
	block, stopped, err := b.captureFlow(lower)
	return block, stopped, blockError(stopped, err)
}

func (b *irBuilder) captureFlow(lower func() error) (ir.Block, bool, error) {
	outer, stopped := b.fn.Body, b.unreachable
	b.fn.Body, b.unreachable = nil, false
	err := lower()
	block, unreachable := b.fn.Body, b.unreachable
	b.fn.Body, b.unreachable = outer, stopped
	return block, unreachable, err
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
	allowUnsupported bool
	order            *evalorder.Analyzer
	locals           map[*types.Var]ir.LocalID
	labels           map[string]ir.LabelID
	jumpTargets      map[ir.LabelID]bool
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

// Only the block that emitted the trap can consume the interrupted expression.
func blockError(unreachable bool, err error) error {
	var unsupported *unsupportedError
	if unreachable && errors.As(err, &unsupported) {
		return nil
	}
	return err
}
