package ir

import "encoding/json"

func (v IntType) MarshalJSON() ([]byte, error) {
	type fields IntType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"int", fields(v)})
}

func (v BoolType) MarshalJSON() ([]byte, error) {
	type fields BoolType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"bool", fields(v)})
}

func (v StringType) MarshalJSON() ([]byte, error) {
	type fields StringType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"string", fields(v)})
}

func (v ArrayType) MarshalJSON() ([]byte, error) {
	type fields ArrayType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"array", fields(v)})
}

func (v SliceType) MarshalJSON() ([]byte, error) {
	type fields SliceType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"slice", fields(v)})
}

func (v MapType) MarshalJSON() ([]byte, error) {
	type fields MapType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"map", fields(v)})
}

func (v StructType) MarshalJSON() ([]byte, error) {
	type fields StructType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"struct", fields(v)})
}

func (v PointerType) MarshalJSON() ([]byte, error) {
	type fields PointerType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"pointer", fields(v)})
}

func (v InterfaceType) MarshalJSON() ([]byte, error) {
	type fields InterfaceType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"interface", fields(v)})
}

func (v NamedType) MarshalJSON() ([]byte, error) {
	type fields NamedType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"named", fields(v)})
}

func (v ExternalType) MarshalJSON() ([]byte, error) {
	type fields ExternalType
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"external", fields(v)})
}

func (v Assign) MarshalJSON() ([]byte, error) {
	type fields Assign
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"assign", fields(v)})
}

func (v Eval) MarshalJSON() ([]byte, error) {
	type fields Eval
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"eval", fields(v)})
}

func (v Call) MarshalJSON() ([]byte, error) {
	type fields Call
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"call", fields(v)})
}

func (v Load) MarshalJSON() ([]byte, error) {
	type fields Load
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"load", fields(v)})
}

func (v AddrOf) MarshalJSON() ([]byte, error) {
	type fields AddrOf
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"addr_of", fields(v)})
}

func (v New) MarshalJSON() ([]byte, error) {
	type fields New
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"new", fields(v)})
}

func (v If) MarshalJSON() ([]byte, error) {
	type fields If
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"if", fields(v)})
}

func (v Loop) MarshalJSON() ([]byte, error) {
	type fields Loop
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"loop", fields(v)})
}

func (v Trap) MarshalJSON() ([]byte, error) {
	type fields Trap
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"trap", fields(v)})
}

func (v Assume) MarshalJSON() ([]byte, error) {
	type fields Assume
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"assume", fields(v)})
}

func (v Assert) MarshalJSON() ([]byte, error) {
	type fields Assert
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"assert", fields(v)})
}

func (v Choose) MarshalJSON() ([]byte, error) {
	type fields Choose
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"choose", fields(v)})
}

func (v Raw) MarshalJSON() ([]byte, error) {
	type fields Raw
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"raw", fields(v)})
}

func (v Label) MarshalJSON() ([]byte, error) {
	type fields Label
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"label", fields(v)})
}

func (v Jump) MarshalJSON() ([]byte, error) {
	type fields Jump
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"jump", fields(v)})
}

func (v Break) MarshalJSON() ([]byte, error) {
	type fields Break
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"break", fields(v)})
}

func (v Continue) MarshalJSON() ([]byte, error) {
	type fields Continue
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"continue", fields(v)})
}

func (v Return) MarshalJSON() ([]byte, error) {
	type fields Return
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"return", fields(v)})
}

func (v Local) MarshalJSON() ([]byte, error) {
	type fields Local
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"local", fields(v)})
}

func (v Global) MarshalJSON() ([]byte, error) {
	type fields Global
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"global", fields(v)})
}

func (v FieldOf) MarshalJSON() ([]byte, error) {
	type fields FieldOf
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"field_of", fields(v)})
}

func (v Index) MarshalJSON() ([]byte, error) {
	type fields Index
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"index", fields(v)})
}

func (v Deref) MarshalJSON() ([]byte, error) {
	type fields Deref
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"deref", fields(v)})
}

func (v Value) MarshalJSON() ([]byte, error) {
	type fields Value
	return json.Marshal(struct {
		Kind string `json:"kind"`
		fields
	}{"value", fields(v)})
}

func (v Const) MarshalJSON() ([]byte, error) {
	var decimal string
	if v.Int != nil {
		decimal = v.Int.String()
	}
	return json.Marshal(struct {
		Kind      string `json:"kind"`
		Type      TypeID `json:"type"`
		Int       string `json:"int,omitempty"`
		Bool      bool   `json:"bool,omitempty"`
		StringHex string `json:"string_hex,omitempty"`
	}{"const", v.Type, decimal, v.Bool, v.StringHex})
}
