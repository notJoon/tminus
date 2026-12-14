package ir

import (
	"encoding/json"
	"math/big"
)

// Place is an assignable location.
type Place interface {
	isPlace()
	json.Marshaler
}

// Root strips field selections from p.
func Root(p Place) Place {
	for {
		f, ok := p.(FieldOf)
		if !ok {
			return p
		}
		p = f.Base
	}
}

type Local struct {
	Local LocalID `json:"local"`
}

type Global struct {
	Global GlobalID `json:"global"`
}

type FieldOf struct {
	Base  Place `json:"base"`
	Field int   `json:"field"`
}

// Index addresses an array, slice or map element.
type Index struct {
	Base  Place   `json:"base"`
	Index Operand `json:"index"`
}

// SliceIndex retains the evaluated slice header across RHS evaluation and writes.
type SliceIndex struct {
	Slice Operand `json:"slice"`
	Index Operand `json:"index"`
}

func (SliceIndex) isPlace() {}

type Deref struct {
	Ptr Operand `json:"ptr"`
}

func (Local) isPlace()   {}
func (Global) isPlace()  {}
func (FieldOf) isPlace() {}
func (Index) isPlace()   {}
func (Deref) isPlace()   {}

type Operand interface {
	isOperand()
	json.Marshaler
}

type Value struct {
	ID ValueID `json:"id"`
}

// Missing literal fields denote the zero value. StringHex preserves arbitrary Go bytes.
type Const struct {
	Type      TypeID   `json:"type"`
	Int       *big.Int `json:"int,omitempty"` // decimal string in JSON
	StringHex string   `json:"string_hex,omitempty"`
	Bool      bool     `json:"bool,omitempty"`
}

func (Value) isOperand() {}
func (Const) isOperand() {}
