package ir

import "encoding/json"

func marshalKind(kind string, v any) ([]byte, error) {
	raw, err := json.Marshal(v)
	if err != nil {
		return nil, err
	}
	prefix := `{"kind":"` + kind + `"`
	if string(raw) == "{}" {
		return []byte(prefix + "}"), nil
	}
	out := make([]byte, 0, len(prefix)+len(raw))
	out = append(out, prefix...)
	out = append(out, ',')
	return append(out, raw[1:]...), nil
}

func (v IntType) MarshalJSON() ([]byte, error)  { type t IntType; return marshalKind("int", t(v)) }
func (v BoolType) MarshalJSON() ([]byte, error) { type t BoolType; return marshalKind("bool", t(v)) }
func (v StringType) MarshalJSON() ([]byte, error) {
	type t StringType
	return marshalKind("string", t(v))
}
func (v ArrayType) MarshalJSON() ([]byte, error) { type t ArrayType; return marshalKind("array", t(v)) }
func (v SliceType) MarshalJSON() ([]byte, error) { type t SliceType; return marshalKind("slice", t(v)) }
func (v MapType) MarshalJSON() ([]byte, error)   { type t MapType; return marshalKind("map", t(v)) }
func (v StructType) MarshalJSON() ([]byte, error) {
	type t StructType
	return marshalKind("struct", t(v))
}
func (v PointerType) MarshalJSON() ([]byte, error) {
	type t PointerType
	return marshalKind("pointer", t(v))
}
func (v InterfaceType) MarshalJSON() ([]byte, error) {
	type t InterfaceType
	return marshalKind("interface", t(v))
}
func (v NamedType) MarshalJSON() ([]byte, error) { type t NamedType; return marshalKind("named", t(v)) }
func (v ExternalType) MarshalJSON() ([]byte, error) {
	type t ExternalType
	return marshalKind("external", t(v))
}

func (v Assign) MarshalJSON() ([]byte, error) { type t Assign; return marshalKind("assign", t(v)) }
func (v Eval) MarshalJSON() ([]byte, error)   { type t Eval; return marshalKind("eval", t(v)) }
func (v Call) MarshalJSON() ([]byte, error)   { type t Call; return marshalKind("call", t(v)) }
func (v Load) MarshalJSON() ([]byte, error)   { type t Load; return marshalKind("load", t(v)) }
func (v AddrOf) MarshalJSON() ([]byte, error) { type t AddrOf; return marshalKind("addr_of", t(v)) }
func (v New) MarshalJSON() ([]byte, error)    { type t New; return marshalKind("new", t(v)) }
func (v If) MarshalJSON() ([]byte, error)     { type t If; return marshalKind("if", t(v)) }
func (v Unwind) MarshalJSON() ([]byte, error) { type t Unwind; return marshalKind("unwind", t(v)) }
func (v Loop) MarshalJSON() ([]byte, error)   { type t Loop; return marshalKind("loop", t(v)) }
func (v Trap) MarshalJSON() ([]byte, error)   { type t Trap; return marshalKind("trap", t(v)) }
func (v Assume) MarshalJSON() ([]byte, error) { type t Assume; return marshalKind("assume", t(v)) }
func (v Assert) MarshalJSON() ([]byte, error) { type t Assert; return marshalKind("assert", t(v)) }
func (v Choose) MarshalJSON() ([]byte, error) { type t Choose; return marshalKind("choose", t(v)) }
func (v Raw) MarshalJSON() ([]byte, error)    { type t Raw; return marshalKind("raw", t(v)) }
func (v Label) MarshalJSON() ([]byte, error)  { type t Label; return marshalKind("label", t(v)) }
func (v Jump) MarshalJSON() ([]byte, error)   { type t Jump; return marshalKind("jump", t(v)) }
func (v Break) MarshalJSON() ([]byte, error)  { type t Break; return marshalKind("break", t(v)) }
func (v Continue) MarshalJSON() ([]byte, error) {
	type t Continue
	return marshalKind("continue", t(v))
}
func (v Return) MarshalJSON() ([]byte, error) { type t Return; return marshalKind("return", t(v)) }

func (v Local) MarshalJSON() ([]byte, error)   { type t Local; return marshalKind("local", t(v)) }
func (v Global) MarshalJSON() ([]byte, error)  { type t Global; return marshalKind("global", t(v)) }
func (v FieldOf) MarshalJSON() ([]byte, error) { type t FieldOf; return marshalKind("field_of", t(v)) }
func (v Index) MarshalJSON() ([]byte, error)   { type t Index; return marshalKind("index", t(v)) }
func (v SliceIndex) MarshalJSON() ([]byte, error) {
	type t SliceIndex
	return marshalKind("slice_index", t(v))
}
func (v Deref) MarshalJSON() ([]byte, error) { type t Deref; return marshalKind("deref", t(v)) }

func (v Value) MarshalJSON() ([]byte, error) { type t Value; return marshalKind("value", t(v)) }

func (v Const) MarshalJSON() ([]byte, error) {
	var decimal string
	if v.Int != nil {
		decimal = v.Int.String()
	}
	return marshalKind("const", struct {
		Type      TypeID `json:"type"`
		Int       string `json:"int,omitempty"`
		Bool      bool   `json:"bool,omitempty"`
		StringHex string `json:"string_hex,omitempty"`
	}{v.Type, decimal, v.Bool, v.StringHex})
}
