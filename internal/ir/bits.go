package ir

// BitsSig is the shape of a supported math/bits function.
type BitsSig struct {
	Width         int // word width of every argument
	Args, Results int
	SignedResult  bool // Len64 and LeadingZeros64 return int
}

var bitsSigs = map[string]BitsSig{
	"bits.Add64":          {Width: 64, Args: 3, Results: 2},
	"bits.Sub64":          {Width: 64, Args: 3, Results: 2},
	"bits.Div64":          {Width: 64, Args: 3, Results: 2},
	"bits.Div32":          {Width: 32, Args: 3, Results: 2},
	"bits.Mul64":          {Width: 64, Args: 2, Results: 2},
	"bits.Len64":          {Width: 64, Args: 1, Results: 1, SignedResult: true},
	"bits.LeadingZeros64": {Width: 64, Args: 1, Results: 1, SignedResult: true},
}

// BitsSignature returns the shape of a supported math/bits function.
func BitsSignature(name string) (BitsSig, bool) {
	sig, ok := bitsSigs[name]
	return sig, ok
}
