package ir

import "encoding/json"

// Type is one entry of the type table.
type Type interface {
	isType()
	json.Marshaler // each variant emits its kind tag, see json.go
}

type IntType struct {
	Bits   int  `json:"bits"`
	Signed bool `json:"signed"`
}

type BoolType struct{}

type StringType struct{}

type ArrayType struct {
	Len  int64  `json:"len"`
	Elem TypeID `json:"elem"`
}

type SliceType struct {
	Elem TypeID `json:"elem"`
}

type MapType struct {
	Key  TypeID `json:"key"`
	Elem TypeID `json:"elem"`
}

type StructType struct {
	Fields []Field `json:"fields"`
}

type Field struct {
	Name string `json:"name"`
	Type TypeID `json:"type"`
}

type PointerType struct {
	ZeroSize bool   `json:"zero_size,omitempty"`
	Elem     TypeID `json:"elem"`
}

type InterfaceType struct {
	Open          bool          `json:"open"`
	Inferred      bool          `json:"inferred,omitempty"`
	ExceededLimit int           `json:"exceeded_limit,omitempty"` // dispatch summarized after exceeding this bound
	MethodCount   int           `json:"method_count"`             // full Go method set, including unselected methods
	Methods       []IfaceMethod `json:"methods"`
	Implementors  []TypeID      `json:"implementors"` // ordered known concrete dynamic types
}

type IfaceMethod struct {
	Index   int      `json:"index"`
	Name    string   `json:"name"`
	Params  []TypeID `json:"params"`
	Results []TypeID `json:"results"`
}

// NamedType keeps declaration identity separate from its underlying type.
type NamedType struct {
	Name       string   `json:"name"`
	Underlying TypeID   `json:"underlying"`
	Methods    []FuncID `json:"methods"`
}

// ExternalType represents an opaque type, including the underlying sort of named functions.
type ExternalType struct {
	Name string `json:"name"`
}

func (IntType) isType()       {}
func (StringType) isType()    {}
func (BoolType) isType()      {}
func (ArrayType) isType()     {}
func (SliceType) isType()     {}
func (MapType) isType()       {}
func (StructType) isType()    {}
func (PointerType) isType()   {}
func (InterfaceType) isType() {}
func (NamedType) isType()     {}
func (ExternalType) isType()  {}

// Underlying follows named types to their concrete type, returning an invalid ID
// for a dangling or cyclic chain in unchecked input.
func (p *Program) Underlying(id TypeID) TypeID {
	for range len(p.Types) {
		if id < 0 || int(id) >= len(p.Types) {
			return -1
		}
		n, ok := p.Types[id].(NamedType)
		if !ok {
			return id
		}
		id = n.Underlying
	}
	return -1
}
