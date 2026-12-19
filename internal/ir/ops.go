package ir

type Op string

const (
	OpPanicked Op = "panicked"

	OpAdd    Op = "add"
	OpSub    Op = "sub"
	OpMul    Op = "mul"
	OpQuo    Op = "quo" // truncates toward zero
	OpRem    Op = "rem"
	OpNeg    Op = "neg"
	OpAnd    Op = "and"
	OpOr     Op = "or"
	OpXor    Op = "xor"
	OpAndNot Op = "and_not"
	OpShl    Op = "shl"
	OpShr    Op = "shr"
	OpCom    Op = "com" // bitwise complement ^x
	OpNot    Op = "not" // && and || are lowered to If
	OpEq     Op = "eq"
	OpNe     Op = "ne"
	OpLt     Op = "lt"
	OpLe     Op = "le"
	OpGt     Op = "gt"
	OpGe     Op = "ge"

	OpConvert    Op = "convert"     // to the Dst type, wraps ints, boxes into interfaces
	OpTypeIs     Op = "type_is"     // interface holds Type
	OpTypeAssert Op = "type_assert" // unwraps after a type_assert Trap
	OpLen        Op = "len"
	OpCap        Op = "cap"
	OpSlice      Op = "slice"     // args: slice, string, or array pointer, lo, hi
	OpStrIndex   Op = "str_index" // args: string, index -> uint8
	OpMapHas     Op = "map_has"   // args: map, key
)

// TrapKind identifies the runtime safety check.
type TrapKind string

const (
	TrapBounds        TrapKind = "bounds"
	TrapSliceBounds   TrapKind = "slice_bounds"
	TrapNilDeref      TrapKind = "nil_deref"
	TrapNilMapWrite   TrapKind = "nil_map_write"
	TrapDivZero       TrapKind = "div_zero"
	TrapDiv64Overflow TrapKind = "div64_overflow"
	TrapBitsCarry     TrapKind = "bits_carry"
	TrapNegativeShift TrapKind = "negative_shift"
	TrapTypeAssert    TrapKind = "type_assert"
	TrapMakeBounds    TrapKind = "make_bounds"
	TrapUnsupported   TrapKind = "unsupported"
	TrapPanic         TrapKind = "no_panic"
)

func (k TrapKind) Valid() bool {
	switch k {
	case TrapBounds, TrapSliceBounds, TrapNilDeref, TrapNilMapWrite,
		TrapDivZero, TrapDiv64Overflow, TrapBitsCarry, TrapNegativeShift,
		TrapTypeAssert, TrapMakeBounds, TrapPanic, TrapUnsupported:
		return true
	}
	return false
}

type CalleeKind string

const (
	CalleeExtern    CalleeKind = "extern"
	CalleeFunc      CalleeKind = "func"      // static call, methods included
	CalleeIface     CalleeKind = "iface"     // dynamic dispatch on Args[0]
	CalleeBuiltin   CalleeKind = "builtin"   // make, append, copy, delete
	CalleeIntrinsic CalleeKind = "intrinsic" // modelled stdlib call, e.g. "sha256.Sum256"
)

type Callee struct {
	Contract *ContractID `json:"contract,omitempty"`
	Kind     CalleeKind  `json:"kind"`
	Func     FuncID      `json:"func"`             // static target or interface dispatch body (zero for an interface summary)
	Method   *int        `json:"method,omitempty"` // index in the complete Go interface method set
	Iface    TypeID      `json:"iface"`            // CalleeIface
	Name     string      `json:"name"`             // method, builtin or intrinsic name
}
