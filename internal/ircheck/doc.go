// Package ircheck validates a CoreDraft and emits the CheckedProgram,
// the JSON serialization boundary consumed by the Rust stages.
package ircheck

import "github.com/notJoon/tminus/internal/ir"

// CheckedProgram is a Program that passed ID range, operand type, call
// signature, def before use and jump target checks. It is read only.
type CheckedProgram struct {
	prog ir.Program
}
