package ir

import "github.com/notJoon/tminus/tm"

func typeFixedBitWidth(t Type) int {
	switch v := t.(type) {
	case IntType:
		return v.Bits
	case BoolType:
		return 1
	case ArrayType:
		if v.Len == 0 {
			return 0
		}
		return -1
	default:
		return 0
	}
}

func VerifyValidExpectEquivalence(s string) {
	got := ValidExpect(s)
	want := s == "sat" || s == "unsat" || s == "error" || s == "vacuous"
	tm.Assert(got == want)
}

func VerifyValidExpectOddLengthBounds(s string) {
	tm.Assume(ValidExpect(s))
	n := len(s)
	tm.Assert(n == 3 || n == 5 || n == 7)
}

func VerifyValidExpectGoHarnessSubsetCounterexample(s string) {
	tm.Expect("sat")
	tm.Assume(ValidExpect(s))
	onlyGoVerdicts := s == "sat" || s == "unsat"
	tm.Assert(onlyGoVerdicts)
}

func VerifyValidExpectFiveByteNonMemberCounterexample(s string) {
	tm.Expect("sat")
	tm.Assume(len(s) == 5)
	tm.Assert(ValidExpect(s))
}

func VerifyTrapKindValidEquivalence(k TrapKind) {
	got := k.Valid()
	want := k == TrapBounds ||
		k == TrapSliceBounds ||
		k == TrapNilDeref ||
		k == TrapNilMapWrite ||
		k == TrapDivZero ||
		k == TrapDiv64Overflow ||
		k == TrapBitsCarry ||
		k == TrapNegativeShift ||
		k == TrapTypeAssert ||
		k == TrapMakeBounds ||
		k == TrapPanic
	tm.Assert(got == want)
}

func VerifyTrapKindLengthBounds(k TrapKind) {
	tm.Assume(k.Valid())
	n := len(k)
	tm.Assert(n >= 6 && n <= 14)
}

func VerifyTrapPanicWireSpellingCounterexample(k TrapKind) {
	tm.Expect("sat")
	tm.Assume(k.Valid())
	tm.Assert(k != "no_panic")
}

func VerifyBindRoleValidEquivalence(r BindRole) {
	got := r.Valid()
	want := r == BindPre ||
		r == BindPost ||
		r == BindSnapshot ||
		r == BindPreObserve ||
		r == BindObserve ||
		r == BindLiteral
	tm.Assert(got == want)
}

func VerifyBindRoleCompositionCounterexample(prefix BindRole, suffix BindRole) {
	tm.Expect("sat")
	tm.Assume(prefix.Valid() && suffix.Valid())
	combined := BindRole(string(prefix) + "_" + string(suffix))
	ok := combined.Valid()
	tm.Assert(ok)
}

func VerifyOriginEmbeddedPromotionAndSpanAliasing(stmtID StmtID, file FileID, start int, end int, delta int) {
	tm.Assume(file >= 0 && start >= 0 && end >= start && delta >= 0 && end <= 1000000 && delta <= 1000)
	sp := Span{File: file, Start: start, End: end, Line: 1, Col: 1}
	assign := Assign{
		DeclInit: true,
		Origin:   Origin{Stmt: stmtID, Span: &sp},
	}
	sp.End = sp.End + delta
	var stmt Stmt = assign
	got := stmt.origin()
	tm.Assert(got.Stmt == stmtID && got.Span == &sp && got.Span.File == file && got.Span.Start == start && got.Span.End == end+delta && got.Spec == nil)
}

func VerifyTypeSwitchClosedWorldClassification(bits int, signed bool, arrLen int64) {
	tm.Assume(bits > 0 && bits <= 256 && arrLen > 0)
	var tInt Type = IntType{Bits: bits, Signed: signed}
	var tBool Type = BoolType{}
	var tStr Type = StringType{}
	var tEmptyArr Type = ArrayType{Len: 0, Elem: 0}
	var tNonEmptyArr Type = ArrayType{Len: arrLen, Elem: 0}
	tm.Assert(typeFixedBitWidth(tInt) == bits)
	tm.Assert(typeFixedBitWidth(tBool) == 1)
	tm.Assert(typeFixedBitWidth(tStr) == 0)
	tm.Assert(typeFixedBitWidth(tEmptyArr) == 0)
	tm.Assert(typeFixedBitWidth(tNonEmptyArr) == -1)
}

func fieldChain(p Place, depth int) Place {
	for i := 0; i < 4; i++ {
		if i < depth {
			p = FieldOf{Base: p}
		}
	}
	return p
}

func VerifyRootFieldChain(id LocalID, depth int) {
	root := Root(fieldChain(Local{Local: id}, depth))
	tm.Assert(root.(Local).Local == id)
}

func VerifyIntTypeEquality(a, b int, x, y bool) {
	left := IntType{Bits: a, Signed: x}
	right := IntType{Bits: b, Signed: y}
	tm.Assert((left == right) == (a == b && x == y))
	tm.Assert((left != right) == (a != b || x != y))
}

func VerifyBitsSignature(name string) {
	sig, ok := BitsSignature(name)
	tm.Assert(ok == (sig.Width == 32 || sig.Width == 64))
	tm.Assert((name == "bits.Div32") == (sig.Width == 32))
}
