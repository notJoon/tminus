package ircheck

import (
	"fmt"

	"github.com/notJoon/tminus/internal/ir"
)

func (fc *funcChecker) checkIntrinsic(s ir.Call) error {
	sig, ok := ir.BitsSignature(s.Callee.Name)
	if !ok || len(s.Args) != sig.Args || len(s.Dsts) != sig.Results {
		return fmt.Errorf("invalid intrinsic signature for %q", s.Callee.Name)
	}
	word := ir.IntType{Bits: sig.Width}
	for _, arg := range s.Args {
		ty, err := fc.operandType(arg)
		if err != nil {
			return err
		}
		if fc.prog.Types[ty] != word {
			return fmt.Errorf("%s argument type mismatch", s.Callee.Name)
		}
	}
	result := ir.IntType{Bits: sig.Width, Signed: sig.SignedResult}
	for _, dst := range s.Dsts {
		ty, err := fc.defineValue(dst)
		if err != nil {
			return err
		}
		if fc.prog.Types[ty] != result {
			return fmt.Errorf("%s result type mismatch", s.Callee.Name)
		}
	}
	return nil
}
