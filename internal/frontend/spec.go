package frontend

// SuiteSpec keeps the existing go2smt .spec.json input format.
// Expression strings are raw SMT-LIB. Unprefixed strings keep that meaning
// while the spec language decision (review 3.2) is pending.
type SuiteSpec struct {
	Implementors map[string][]string `json:"implementors,omitempty"`
	sourceRoot   string
	stdlib       bool
	SuiteName    string             `json:"suite_name"`
	PackageDir   string             `json:"package_dir"` // relative to the spec, or rooted at ${GOROOT} or ${GNO_DIR}
	Files        []string           `json:"files,omitempty"`
	SMTDefs      []string           `json:"smt_defs,omitempty"` // prepended to every spec's SMTDefs
	Specs        []VerificationSpec `json:"specs"`
}

type VerificationSpec struct {
	sourcePath     string
	predicates     map[string]*Predicate
	OpaqueFunction []string            `json:"opaque_function,omitempty"`
	Opaque         []string            `json:"opaque,omitempty"`
	Contracts      map[string][]string `json:"contracts,omitempty"`
	RecursionDepth *int                `json:"recursion_depth,omitempty"`
	Observe        []string            `json:"observe,omitempty"`
	Outcome        string              `json:"outcome,omitempty"`
	ID             string              `json:"id"`
	Description    string              `json:"description"`
	Expect         string              `json:"expect,omitempty"`           // defaults to "unsat"
	MaxLoopUnroll  int                 `json:"max_loop_unroll,omitempty"`  // default 34
	FuncLoopUnroll map[string]int      `json:"func_loop_unroll,omitempty"` // unimplemented go2smt field
	CheckSafety    *bool               `json:"check_safety,omitempty"`     // default true
	SkipInit       bool                `json:"skip_init,omitempty"`        // skips init() funcs, globals still initialize
	SMTDefs        []string            `json:"smt_defs,omitempty"`         // `(define-fun ...)` or `(define-sort ...)`
	Decls          []DeclSpec          `json:"decls"`
	Preconditions  []string            `json:"preconditions,omitempty"`
	Steps          []CallStep          `json:"steps"` // slice order is execution order
	Postconditions []string            `json:"postconditions"`
}

type DeclSpec struct {
	Name   string `json:"name"`
	Type   string `json:"type"`              // Go type syntax
	MaxCap int    `json:"max_cap,omitempty"` // unimplemented go2smt field
	LenSym string `json:"len_sym,omitempty"` // unimplemented go2smt field
}

// CallStep calls a function or assigns a struct field.
type CallStep struct {
	Snapshot string   `json:"snapshot,omitempty"`
	Receiver string   `json:"receiver,omitempty"`
	Call     string   `json:"call,omitempty"`    // "F" or "T.M"
	Args     []string `json:"args,omitempty"`    // variable names or SMT expressions
	Returns  []string `json:"returns,omitempty"` // fresh names, "_" skips

	SetField   string `json:"set_field,omitempty"` // <var>.<field>
	FieldValue string `json:"field_value,omitempty"`

	// Unimplemented go2smt fields.
	SetArraySlot string `json:"set_array_slot,omitempty"`
	GetArraySlot string `json:"get_array_slot,omitempty"`
	SlotIndex    string `json:"slot_index,omitempty"`
	SlotValue    string `json:"slot_value,omitempty"`
	CloneFrom    string `json:"clone_from,omitempty"`
	CloneTo      string `json:"clone_to,omitempty"`
}
