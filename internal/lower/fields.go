package lower

import (
	"fmt"
	"go/types"
)

// fieldUses maps each Go struct type (up to types.Identical) to its source-to-projected field indexes.
type fieldUses map[*types.Struct][]int

func (u fieldUses) projection(st *types.Struct) []int {
	if key, ok := identicalKey(u, st); ok {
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

func (u fieldUses) finish() {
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

func fieldStruct(t types.Type) *types.Struct {
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	st, _ := t.Underlying().(*types.Struct)
	return st
}

func walkFields(t types.Type, path []int, visit func(*types.Struct, int)) types.Type {
	for _, i := range path {
		st := fieldStruct(t)
		if visit != nil {
			visit(st, i)
		}
		t = st.Field(i).Type()
	}
	return t
}

func (u fieldUses) mark(t types.Type, path []int) types.Type {
	return walkFields(t, path, func(st *types.Struct, i int) { u.projection(st)[i] = 0 })
}

// An omitted field could otherwise make two different inputs look equal to the solver.
func (u fieldUses) functionInput(t types.Type, path map[types.Type]bool) error {
	if path[t] {
		return fmt.Errorf("recursive reachable type %s has no finite input layout", t)
	}
	path[t] = true
	defer delete(path, t)
	switch v := t.Underlying().(type) {
	case *types.Pointer:
		return u.functionInput(v.Elem(), path)
	case *types.Struct:
		for i := range v.NumFields() {
			if err := u.functionInput(u.mark(t, []int{i}), path); err != nil {
				return fmt.Errorf("field %s: %w", v.Field(i).Name(), err)
			}
		}
	case *types.Array:
		return u.functionInput(v.Elem(), path)
	case *types.Basic:
	default:
		return fmt.Errorf("cannot snapshot reachable %s", t)
	}
	return nil
}

func (u fieldUses) whole(t types.Type) {
	if st, ok := t.Underlying().(*types.Struct); ok {
		for i := range st.NumFields() {
			u.whole(u.mark(st, []int{i}))
		}
	}
}
