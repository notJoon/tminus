// Package ir defines the structural IR built by lowering and validated by
// the checker. The JSON form of Program is the boundary read by the Rust stages.
//
// JSON conventions shared with crates/vcgen/src/ir.rs:
//   - Type, Stmt, Place and Operand variants carry a snake_case "kind" tag next to their fields.
//   - Statements carry stmt, optional span and optional spec alongside kind.
//   - Integer constants are decimal strings.
//   - Nil slices and maps encode as null and are read as empty collections.
//   - IDs are indexes into the owning table.
package ir

// Version is the JSON format version written to Program.Version.
const Version = 5

type (
	ContractID int
	FileID     int
	TypeID     int
	FuncID     int
	GlobalID   int
	LocalID    int // assignable storage, may be written many times
	ValueID    int // evaluated temporary, defined once
	LabelID    int // valid inside one func
	StmtID     int // unique inside one func, assigned in preorder
)

// Program holds every table of one lowered suite.
type Program struct {
	Version         int          `json:"version"`
	ContractTargets []string     `json:"contract_targets,omitempty"`
	Files           []File       `json:"files"`
	Types           []Type       `json:"types"`
	Funcs           []Func       `json:"funcs"`       // source declaration order, then spec harnesses
	Globals         []GlobalDecl `json:"globals"`     // source declaration order
	GlobalInit      FuncID       `json:"global_init"` // synthetic func running global initializers in init order
	InitFuncs       []FuncID     `json:"init_funcs"`  // package init() funcs in execution order
	Specs           []Spec       `json:"specs"`       // spec input order

	// Go spellings lost during lowering, for reporting interface candidate sets.
	TypeLabels map[TypeID]string `json:"type_labels,omitempty"`
}

type File struct {
	Path string `json:"path"`
}

// Span is a byte range of a source file.
type Span struct {
	File  FileID `json:"file"`
	Start int    `json:"start"`
	End   int    `json:"end"`
	Line  int    `json:"line"`
	Col   int    `json:"col"`
}

// SpecPath names a spec field, e.g. {"AUTO_MM_02", "postconditions[2]"}.
type SpecPath struct {
	Spec  string `json:"spec"`
	Field string `json:"field"`
}

// Origin attributes a statement to Go source or to a spec field.
type Origin struct {
	Stmt StmtID    `json:"stmt"`
	Span *Span     `json:"span,omitempty"`
	Spec *SpecPath `json:"spec,omitempty"`
}

type LiteralBind struct {
	Name      string `json:"name"`
	StringHex string `json:"string_hex"`
}

type Predicate struct {
	Text     string        `json:"text"`
	Symbols  []string      `json:"symbols"`
	Literals []LiteralBind `json:"literals,omitempty"`
}

// ScanReplay is the Go call shape of a scanned entry point for native playback.
type ScanReplay struct {
	Package string `json:"package"`
	Func    string `json:"func"`
	// Method reports that the first parameter is the receiver.
	Method   bool `json:"method,omitempty"`
	Variadic bool `json:"variadic,omitempty"`
	// Params lists the receiver and parameters in declaration order.
	Params  []ReplayParam  `json:"params"`
	Imports []ReplayImport `json:"imports,omitempty"`
	// Skip explains why playback cannot spell the call.
	Skip string `json:"skip,omitempty"`
}

// ReplayParam is a parameter whose type is spelled inside the scanned package.
type ReplayParam struct {
	Inaccessible []string `json:"inaccessible,omitempty"`
	Name         string   `json:"name"`
	Type         string   `json:"type"`
}

// ReplayImport is an import needed to spell ReplayParam types.
type ReplayImport struct {
	Name string `json:"name"`
	Path string `json:"path"`
}

// Spec is one verification spec. Its harness is a synthetic func with Assume and Assert.
type Spec struct {
	// Replay is set on scan specs and excluded from IR hashes.
	Replay                      *ScanReplay       `json:"replay,omitempty"`
	PrivateInputs               map[string]string `json:"private_inputs,omitempty"`
	ReceiverHasUnexportedFields bool              `json:"receiver_has_unexported_fields,omitempty"`

	OpaqueFunction []string                   `json:"opaque_function,omitempty"`
	Opaque         []string                   `json:"opaque,omitempty"`
	Contracts      map[ContractID][]Predicate `json:"contracts,omitempty"`
	RecursionDepth *int                       `json:"recursion_depth,omitempty"`
	AllowPanic     bool                       `json:"allow_panic,omitempty"`
	ID             string                     `json:"id"` // spec.Case.ID
	Description    string                     `json:"description"`
	Harness        FuncID                     `json:"harness"`
	Expect         Expect                     `json:"expect"` // checked by Expect.Valid
	CheckSafety    bool                       `json:"check_safety"`
	SkipInit       bool                       `json:"skip_init"`
	LoopFuel       int                        `json:"loop_fuel"`
	FuncLoopFuel   map[FuncID]int             `json:"func_loop_fuel"`
	SMTDefs        []RawDef                   `json:"smt_defs"` // suite defs, then spec defs
}

// Expect is the expected verification verdict for a spec.
type Expect string

const (
	ExpectSat     Expect = "sat"
	ExpectUnsat   Expect = "unsat"
	ExpectError   Expect = "error"
	ExpectVacuous Expect = "vacuous"
)

// Valid reports whether e is an accepted spec expectation.
func (e Expect) Valid() bool {
	switch e {
	case ExpectSat, ExpectUnsat, ExpectError, ExpectVacuous:
		return true
	}
	return false
}

// ValidExpect reports whether expect is an accepted spec expectation.
func ValidExpect(expect string) bool {
	return Expect(expect).Valid()
}

// RawDef is a raw SMT `define-fun` or `define-sort` from a spec.
type RawDef struct {
	Text string   `json:"text"`
	Spec SpecPath `json:"spec"`
}

type GlobalDecl struct {
	Name string `json:"name"`
	Type TypeID `json:"type"`
	Span Span   `json:"span"`
}
