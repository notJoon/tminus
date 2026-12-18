// Package call_closure computes the immutable reachability, generic
// specialization, struct field projection, constant-table, opaque-error, and
// interface-world facts required before IR emission.
package call_closure

import (
	"fmt"
	"go/types"
)

// IdenticalKey looks up target in m using types.Identical equality.
func IdenticalKey[T interface {
	comparable
	types.Type
}, V any](m map[T]V, target T) (T, bool) {
	if _, ok := m[target]; ok {
		return target, true
	}
	for k := range m {
		if types.Identical(k, target) {
			return k, true
		}
	}
	return target, false
}

// IsScalar reports whether t's underlying type is a modeled integer, boolean, or string.
func IsScalar(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
}

// FieldUses maps each Go struct type (up to types.Identical) to its source-to-projected field indexes.
type FieldUses map[*types.Struct][]int

// Projection returns the source-to-projected field index slice for st, allocating one if needed.
func (u FieldUses) Projection(st *types.Struct) []int {
	if key, ok := IdenticalKey(u, st); ok {
		p := u[key]
		u[st] = p
		return p
	}
	p := make([]int, st.NumFields())
	for i := range p {
		p[i] = -1
	}
	u[st] = p
	return p
}

// Finish assigns dense projected indexes to all marked fields.
func (u FieldUses) Finish() {
	for _, p := range u {
		next := 0
		for i, v := range p {
			if v >= 0 {
				p[i] = next
				next++
			}
		}
	}
}

// FieldStruct unwraps a pointer if present and returns the underlying struct type, or nil.
func FieldStruct(t types.Type) *types.Struct {
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	st, _ := t.Underlying().(*types.Struct)
	return st
}

// WalkFields traverses a chain of struct field indexes starting from t, invoking visit on each step.
func WalkFields(t types.Type, path []int, visit func(*types.Struct, int)) types.Type {
	for _, i := range path {
		st := FieldStruct(t)
		if visit != nil {
			visit(st, i)
		}
		t = st.Field(i).Type()
	}
	return t
}

// Mark records every field along path starting from t as used.
func (u FieldUses) Mark(t types.Type, path []int) types.Type {
	return WalkFields(t, path, func(st *types.Struct, i int) { u.Projection(st)[i] = 0 })
}

// FunctionInput marks all fields reachable through a symbolic function input,
// rejecting recursive layouts and unmodeled types.
func (u FieldUses) FunctionInput(t types.Type, path map[types.Type]bool) error {
	if path[t] {
		return fmt.Errorf("recursive reachable type %s has no finite input layout", t)
	}
	path[t] = true
	defer delete(path, t)
	switch v := t.Underlying().(type) {
	case *types.Pointer:
		return u.FunctionInput(v.Elem(), path)
	case *types.Struct:
		for i := range v.NumFields() {
			if err := u.FunctionInput(u.Mark(t, []int{i}), path); err != nil {
				return fmt.Errorf("field %s: %w", v.Field(i).Name(), err)
			}
		}
	case *types.Array:
		return u.FunctionInput(v.Elem(), path)
	case *types.Basic:
	default:
		return fmt.Errorf("cannot snapshot reachable %s", t)
	}
	return nil
}

// Whole recursively marks every field of t if t's underlying type is a struct.
func (u FieldUses) Whole(t types.Type) {
	if st, ok := t.Underlying().(*types.Struct); ok {
		for i := range st.NumFields() {
			u.Whole(u.Mark(st, []int{i}))
		}
	}
}
