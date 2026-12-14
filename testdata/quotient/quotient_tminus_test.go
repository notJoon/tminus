package semantics

import proof "github.com/notJoon/tminus/tm"

func VerifyQuotient(d int) {
	proof.Assume(d == 3)
	r := Quotient(d)
	proof.Assert(r == 4)
}

func VerifyWrongQuotient(d int) {
	proof.Assume(d == 3)
	r := Quotient(d)
	proof.Assert(r == 5)
}

func VerifyDivisor(d int) {
	r := Quotient(d)
	proof.Assert(r == r)
}

func VerifyContradiction(d int) {
	proof.Assume(d == 0)
	proof.Assume(d != 0)
	proof.Assert(false)
}
