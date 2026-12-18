package ir

import "encoding/json"

type Func struct {
	Contract *ContractID `json:"contract,omitempty"`
	Name     string      `json:"name"` // "F", "T.M", "init#1" or a harness spec ID
	Recv     *Receiver   `json:"recv,omitempty"`
	Params   []LocalID   `json:"params"` // receiver first for methods
	Results  []TypeID    `json:"results"`
	Locals   []LocalDecl `json:"locals"`
	Values   []TypeID    `json:"values"` // type of each ValueID
	Labels   int         `json:"labels"` // LabelIDs are 0 to Labels-1
	Body     Block       `json:"body"`
	Span     *Span       `json:"span,omitempty"` // nil for synthetic funcs
	Hash     string      `json:"hash,omitempty"` // SHA-256 of the formatted decl, for drift detection
}

type Receiver struct {
	Type TypeID `json:"type"` // NamedType
	Ptr  bool   `json:"ptr"`
}

type LocalDecl struct {
	Name string `json:"name"`
	Type TypeID `json:"type"`
	Span *Span  `json:"span,omitempty"`
}

type Block []Stmt

// Stmt is one IR command. Every variant embeds Origin.
type Stmt interface {
	origin() Origin
	json.Marshaler
}

func (o Origin) origin() Origin { return o }

// Assign stores Src into Dst. Parallel assignment is already serialized
// through temporaries.
type Assign struct {
	DeclInit bool `json:"decl_init,omitempty"`
	Origin
	Dst Place   `json:"dst"`
	Src Operand `json:"src"`
}

// Eval computes a pure operation. The result type is Values[Dst].
type Eval struct {
	Origin
	Dst  ValueID   `json:"dst"`
	Op   Op        `json:"op"`
	Args []Operand `json:"args"`
	Type TypeID    `json:"type"` // asserted type for OpTypeIs and OpTypeAssert
}

type Call struct {
	Origin
	Dsts   []ValueID `json:"dsts"`
	Callee Callee    `json:"callee"`
	Args   []Operand `json:"args"` // receiver first for methods
}

type Load struct {
	Origin
	Dst ValueID `json:"dst"`
	Src Place   `json:"src"`
}

// AddrOf takes the address of an addressable place.
type AddrOf struct {
	Origin
	Dst ValueID `json:"dst"`
	Src Place   `json:"src"`
}

// New allocates a zero object of Type. Dst is a pointer to it.
type New struct {
	Origin
	Dst  ValueID `json:"dst"`
	Type TypeID  `json:"type"`
}

type If struct {
	Origin
	Cond Operand `json:"cond"`
	Then Block   `json:"then"`
	Else Block   `json:"else"`
}

// Unwind runs one deferred action with any pending panic suspended.
type Unwind struct {
	Origin
	Body Block `json:"body"`
}

// Loop runs Head, exits when Cond is false, then runs Body and Post.
// Continue jumps to Post. Fuel comes from the harness.
type Loop struct {
	Origin
	Head Block   `json:"head"`
	Cond Operand `json:"cond"`
	Body Block   `json:"body"`
	Post Block   `json:"post"`
}

// Trap checks a runtime condition at its evaluation point.
type Trap struct {
	Origin
	Reason string   `json:"reason,omitempty"`
	Kind   TrapKind `json:"trap"`
	Cond   Operand  `json:"cond"`
}

// Assume holds only in harnesses.
type Assume struct {
	Origin
	Cond Operand `json:"cond"`
}

// Assert holds only in harnesses (postconditions).
type Assert struct {
	Origin
	Locals []LocalID `json:"locals,omitempty"`
	Cond   Operand   `json:"cond"`
}

// Choose binds an unconstrained value of type Values[Dst] (spec decls).
type Choose struct {
	Origin
	Input string  `json:"input,omitempty"`
	Dst   ValueID `json:"dst"`
}

// Raw is a raw SMT expression from a spec. Binds name the SMT symbols it
// may reference, e.g. pre_x or post_z_elems_arr.
type Raw struct {
	Origin
	Dst   ValueID `json:"dst"`
	Text  string  `json:"text"`
	Binds []Bind  `json:"binds"`
}

type BindRole string

const (
	BindPre        BindRole = "pre"
	BindPost       BindRole = "post"
	BindSnapshot   BindRole = "snapshot"
	BindPreObserve BindRole = "pre_observe"
	BindObserve    BindRole = "observe"
	BindLiteral    BindRole = "literal"
)

func (r BindRole) Valid() bool {
	switch r {
	case BindPre, BindPost, BindSnapshot, BindPreObserve, BindObserve, BindLiteral:
		return true
	}
	return false
}

type Bind struct {
	Role       BindRole `json:"role"`
	Referenced bool     `json:"referenced,omitempty"`
	Name       string   `json:"name"`
	Val        Operand  `json:"val"`
}

type Label struct {
	Origin
	Target LabelID `json:"target"`
}

// Jump is a supported forward goto.
type Jump struct {
	Origin
	Target LabelID `json:"target"`
}

type Break struct{ Origin }

type Continue struct{ Origin }

type Return struct {
	Origin
	Vals []Operand `json:"vals"`
}
