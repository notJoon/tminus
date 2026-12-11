// Package lower lowers Go functions and suite specs into IR functions,
// producing a CoreDraft. Specs become harness functions with assume/assert.
package lower

import "github.com/notJoon/tminus/internal/ir"

// CoreDraft is the unchecked IR table. Lowering owns and mutates it until the
// checker accepts it.
type CoreDraft struct {
	ir.Program
}
