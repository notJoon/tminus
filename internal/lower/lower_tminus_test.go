package lower

import (
	"go/types"
	"math/bits"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
	"github.com/notJoon/tminus/tm"
)

func highUint64(x uint64) bool {
	return x >= 1<<63
}

func validTypeID(ty ir.TypeID) bool {
	return ty >= 0
}

func boundedStmtID(id ir.StmtID) bool {
	return id >= 0 && id < 1_000_000
}

func inPairRange(idx ir.ValueID) bool {
	return idx >= 0 && idx < 2
}

func matchesDefaultHarnessSpec(s ir.Spec, id string, fn ir.FuncID) bool {
	return s.ID == id &&
		s.Harness == fn &&
		s.Expect == "unsat" &&
		s.CheckSafety &&
		s.LoopFuel == spec.DefaultMaxLoopUnroll &&
		!s.AllowPanic &&
		!s.SkipInit &&
		s.RecursionDepth == nil
}

// Verifies untypedNil() sentinel representation and exact characterization of isUntypedNil on ir.Const.
func VerifyUntypedNilCharacterization(ty ir.TypeID) {
	sentinel := untypedNil()
	tm.Assert(sentinel.Type == -1)
	tm.Assert(isUntypedNil(sentinel))
	tm.Assert(isUntypedNil(ir.Const{Type: ty}) == (ty == -1))
}

// Verifies isUntypedNil returns false for valid TypeIDs, ir.Value operands, and nil interfaces.
func VerifyIsUntypedNilNonConstOperands(ty ir.TypeID, id ir.ValueID) {
	tm.Assume(validTypeID(ty))
	var zero ir.Operand
	tm.Assert(!isUntypedNil(ir.Const{Type: ty}))
	tm.Assert(!isUntypedNil(ir.Value{ID: id}))
	tm.Assert(!isUntypedNil(zero))
}

// Counterexample + playback: finds exact sentinel TypeID (-1) satisfying isUntypedNil.
func VerifyIsUntypedNilSentinelSat(ty ir.TypeID) {
	tm.Expect("sat")
	got := isUntypedNil(ir.Const{Type: ty})
	tm.Assert(!got)
}

// Verifies lowerer.isGoProofRoot checks both mode == ModeGoProof and pointer identity f == l.root.
func VerifyIsHarnessRootModeAndPointer(mode FuncMode) {
	root := &types.Func{}
	other := &types.Func{}
	l := lowerer{root: root, mode: mode}
	tm.Assert(l.isGoProofRoot(root) == (mode == ModeGoProof))
	tm.Assert(!l.isGoProofRoot(other))
	tm.Assert(!l.isGoProofRoot(nil))
}

// Counterexample + playback: when l.root is nil and mode == ModeGoProof (1), isGoProofRoot(nil) is true.
func VerifyIsHarnessRootZeroReceiverNilMatchSat(mode FuncMode) {
	tm.Expect("sat")
	l := lowerer{root: nil, mode: mode}
	matched := l.isGoProofRoot(nil)
	tm.Assert(!matched)
}

// Verifies irBuilder.origin allocates consecutive StmtIDs and preserves Span pointers without Spec paths.
func VerifyIRBuilderOriginSequence(start ir.StmtID, line, col int) {
	tm.Assume(boundedStmtID(start))
	sp := &ir.Span{Line: line, Col: col}
	b := irBuilder{nextStmt: start}
	o1 := b.origin(sp)
	o2 := b.origin(nil)
	tm.Assert(o1.Stmt == start && o2.Stmt == start+1 && b.nextStmt == start+2)
	tm.Assert(o1.Span == sp && o1.Span.Line == line && o1.Span.Col == col)
	tm.Assert(o2.Span == nil && o1.Spec == nil && o2.Spec == nil)
}

// Verifies specBuilder.specOrigin increments embedded StmtIDs and allocates distinct SpecPath metadata.
func VerifySpecBuilderOriginAllocations(specID, fieldA, fieldB string, start ir.StmtID) {
	tm.Assume(boundedStmtID(start))
	vs := spec.Case{ID: specID}
	sb := specBuilder{
		irBuilder: irBuilder{nextStmt: start},
		spec:      &vs,
	}
	o1 := sb.specOrigin(fieldA)
	o2 := sb.specOrigin(fieldB)
	tm.Assert(o1.Stmt == start && o2.Stmt == start+1 && sb.nextStmt == start+2)
	tm.Assert(o1.Span == nil && o2.Span == nil)
	tm.Assert(o1.Spec != nil && o2.Spec != nil && o1.Spec != o2.Spec)
	tm.Assert(o1.Spec.Spec == specID && o1.Spec.Field == fieldA)
	tm.Assert(o2.Spec.Spec == specID && o2.Spec.Field == fieldB)
}

// Safety counterexample + playback: specBuilder.specOrigin dereferences a nil spec pointer.
func VerifySpecBuilderNilSpecDerefSat(field string) {
	tm.Expect("sat")
	sb := specBuilder{}
	_ = sb.specOrigin(field)
	tm.Assert(true)
}

// Verifies harnessSpec populates default expectation, safety flag, and loop fuel.
func VerifyHarnessSpecInvariants(id string, fn ir.FuncID) {
	s := harnessSpec(id, fn)
	tm.Assert(matchesDefaultHarnessSpec(s, id, fn))
}

// Verifies irBuilder.operandType extracts Const.Type (even on nil receiver) and indexes fn.Values for Value.
func VerifyOperandTypeDispatch(t0, t1, constTy ir.TypeID, idx ir.ValueID) {
	tm.Assume(inPairRange(idx))
	b := irBuilder{fn: ir.Func{Values: []ir.TypeID{t0, t1}}}
	var nilBuilder *irBuilder
	gotConst := b.operandType(ir.Const{Type: constTy})
	gotNilRecv := nilBuilder.operandType(ir.Const{Type: constTy})
	gotVal := b.operandType(ir.Value{ID: idx})
	tm.Assert(gotConst == constTy && gotNilRecv == constTy)
	tm.Assert((idx == 0 && gotVal == t0) || (idx == 1 && gotVal == t1))
}

// Safety counterexample + playback: out-of-bounds ValueID triggers slice bounds panic in operandType.
func VerifyOperandTypeOutOfBoundsSat(t0, t1 ir.TypeID, idx ir.ValueID) {
	tm.Expect("sat")
	b := irBuilder{fn: ir.Func{Values: []ir.TypeID{t0, t1}}}
	_ = b.operandType(ir.Value{ID: idx})
	tm.Assert(true)
}

// Safety counterexample + playback: nil ir.Operand triggers type-assertion panic in operandType.
func VerifyOperandTypeNilInterfaceSat(t0 ir.TypeID) {
	tm.Expect("sat")
	b := irBuilder{fn: ir.Func{Values: []ir.TypeID{t0}}}
	var op ir.Operand
	_ = b.operandType(op)
	tm.Assert(true)
}

// Verifies math/bits intrinsics modeled by internal/lower (Len64 + LeadingZeros64 == 64, Add64/Sub64 inverse).
func VerifyBitsIntrinsicsIdentity(x, y uint64) {
	sum, carry := bits.Add64(x, y, 0)
	diff, borrow := bits.Sub64(sum, y, 0)
	tm.Assert(bits.Len64(x)+bits.LeadingZeros64(x) == 64)
	tm.Assert(diff == x && carry == borrow)
}

// Counterexample + playback on uint64 >= 2^63 (> math.MaxInt64) with math/bits intrinsic.
func VerifyBitsHighUint64Sat(x uint64) {
	tm.Expect("sat")
	tm.Assume(highUint64(x))
	lz := bits.LeadingZeros64(x)
	tm.Assert(lz > 0)
}

// Safety counterexample + playback: bits.Div64 traps when hi >= div even for nonzero divisor.
func nonzeroDivisor(div uint64) bool {
	return div > 0
}

func VerifyBitsDiv64OverflowSat(hi, lo, div uint64) {
	tm.Expect("sat")
	tm.Assume(nonzeroDivisor(div))
	_, _ = bits.Div64(hi, lo, div)
	tm.Assert(true)
}

// Verifies breakTo target classification across breakNone, breakLoop, and breakLabel.
func VerifyBreakTargetClassification(label ir.LabelID) {
	none := breakTo{}
	loop := breakTo{kind: breakLoop}
	labeled := breakTo{kind: breakLabel, label: label}
	tm.Assert(none.kind == breakNone && none.label == 0)
	tm.Assert(loop.kind == breakLoop && loop.kind != breakLabel)
	tm.Assert(labeled.kind == breakLabel && labeled.label == label)
}

// Verifies intrinsicKind.String is nonempty exactly for the four tm intrinsics and is injective.
func VerifyIntrinsicKindString(k, j intrinsicKind) {
	name := k.String()
	tm.Assert((name != "") == (k >= intrinsicAssume && k <= intrinsicLoopFuel))
	tm.Assert(name == "" || k == j || name != j.String())
}

// Verifies irBuilder.origin and specBuilder.specOrigin share one counter, so interleaved
// source and spec origins never reuse a StmtID.
func VerifyInterleavedOriginsUnique(specID, field string, start ir.StmtID, line int) {
	tm.Assume(boundedStmtID(start))
	sb := specBuilder{irBuilder: irBuilder{nextStmt: start}, spec: &spec.Case{ID: specID}}
	a := sb.origin(&ir.Span{Line: line})
	b := sb.specOrigin(field)
	c := sb.origin(nil)
	tm.Assert(a.Stmt == start && b.Stmt == start+1 && c.Stmt == start+2)
	tm.Assert(a.Spec == nil && c.Spec == nil && b.Spec != nil && b.Spec.Field == field)
}

func VerifyNilSyncMutexOp() {
	tm.Assert(!isSyncMutexOp(nil))
}

func VerifyBitsLenWidths(a uint, b uint8, c uint16, d uint32) {
	tm.Assert(bits.Len(a)+bits.LeadingZeros(a) == 64)
	tm.Assert(bits.Len8(b)+bits.LeadingZeros8(b) == 8)
	tm.Assert(bits.Len16(c)+bits.LeadingZeros16(c) == 16)
	tm.Assert(bits.Len32(d)+bits.LeadingZeros32(d) == 32)
}

func VerifyBitsLen8Sat(b uint8) {
	tm.Expect("sat")
	tm.Assert(bits.Len8(b) <= 7)
}

func VerifyBuiltinNew(x int) {
	p := new(int)
	q := new(x)
	tm.Assert(p != nil && *p == 0)
	tm.Assert(q != nil && *q == x)
	tm.Assert(p != q)
}

func VerifyBuiltinNewWrongSat(x int) {
	tm.Expect("sat")
	p := new(x)
	tm.Assert(*p == 0)
}

const hexDigits = "0123456789abcdef"

func VerifyConstStringIndex(i uint8) {
	tm.Assume(i < 16)
	b := hexDigits[i]
	if i < 10 {
		tm.Assert(b == '0'+i)
	} else {
		tm.Assert(b == 'a'+(i-10))
	}
}

func VerifyConstStringIndexBoundsSat(i int) {
	tm.Expect("sat")
	_ = hexDigits[i]
	tm.Assert(true)
}
