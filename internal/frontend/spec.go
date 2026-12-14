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
	FuncLoopUnroll map[string]int      `json:"func_loop_unroll,omitempty"` // keyed by "F" or "T.M"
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
	MaxCap int    `json:"max_cap,omitempty"` // slices only, default 34
	LenSym string `json:"len_sym,omitempty"` // slices only, SMT length expression
}

// CallStep is a call or a harness setup helper. The first set field picks the
// kind in this order: CloneFrom, SetArraySlot, GetArraySlot, SetField, Call.
type CallStep struct {
	Snapshot string   `json:"snapshot,omitempty"`
	Receiver string   `json:"receiver,omitempty"`
	Call     string   `json:"call,omitempty"`    // "F" or "T.M"
	Args     []string `json:"args,omitempty"`    // variable names or SMT expressions
	Returns  []string `json:"returns,omitempty"` // fresh names, "_" skips

	SetArraySlot string `json:"set_array_slot,omitempty"` // `<var>` or `<var>.<field>`, write has no bounds check
	GetArraySlot string `json:"get_array_slot,omitempty"` // reads into Returns[0]
	SlotIndex    string `json:"slot_index,omitempty"`
	SlotValue    string `json:"slot_value,omitempty"`
	SetField     string `json:"set_field,omitempty"` // `<var>.<field>`
	FieldValue   string `json:"field_value,omitempty"`
	CloneFrom    string `json:"clone_from,omitempty"` // deep copy, pointers get a fresh object
	CloneTo      string `json:"clone_to,omitempty"`
}
