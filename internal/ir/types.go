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
	Elem TypeID `json:"elem"`
}

type InterfaceType struct {
	KnownMatches []TypeID      `json:"known_matches,omitempty"` // concrete tags satisfying an open interface
	Methods      []IfaceMethod `json:"methods"`
	Implementors []TypeID      `json:"implementors"` // ordered concrete dynamic types in the closed world
}

type IfaceMethod struct {
	SignatureOmitted bool     `json:"signature_omitted,omitempty"`
	Name             string   `json:"name"`
	Params           []TypeID `json:"params"`
	Results          []TypeID `json:"results"`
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

// Underlying follows named types to their concrete type.
func (p *Program) Underlying(id TypeID) TypeID {
	for {
		n, ok := p.Types[id].(NamedType)
		if !ok {
			return id
		}
		id = n.Underlying
	}
}
