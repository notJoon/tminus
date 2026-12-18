package call_closure

import (
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/spec"
)

const maxImplementors = 8

func configuredWorld(pkg *frontend.TypedPackage, suite *spec.Suite) (map[types.Type][]types.Type, []*types.TypeName, error) {
	worlds := map[types.Type][]types.Type{}
	var names []*types.TypeName
	for _, key := range slices.Sorted(maps.Keys(suite.Implementors)) {
		t, _, err := pkg.ResolveType(key)
		if err != nil {
			return nil, nil, err
		}
		t = types.Unalias(t)
		iface, ok := t.Underlying().(*types.Interface)
		if !ok {
			return nil, nil, fmt.Errorf("implementors: %s is not an interface", key)
		}
		if _, exists := IdenticalKey(worlds, t); exists {
			return nil, nil, fmt.Errorf("duplicate implementors for %s", key)
		}
		worlds[t] = nil
		for _, text := range suite.Implementors[key] {
			impl, refs, err := pkg.ResolveType(text)
			if err != nil {
				return nil, nil, err
			}
			impl = types.Unalias(impl)
			if types.IsInterface(impl) || !types.Implements(impl, iface) {
				return nil, nil, fmt.Errorf("implementors: %s is not a concrete implementation of %s", text, key)
			}
			if slices.ContainsFunc(worlds[t], func(u types.Type) bool { return types.Identical(u, impl) }) {
				return nil, nil, fmt.Errorf("duplicate implementor %s", text)
			}
			worlds[t] = append(worlds[t], impl)
			names = append(names, refs...)
		}
	}
	return worlds, names, nil
}

// WorldCache caches explicit and inferred concrete implementor sets for interfaces.
type WorldCache struct {
	explicit   map[types.Type][]types.Type
	candidates []types.Type
	inferred   map[types.Type]inferredWorld
}

type inferredWorld struct {
	checked int
	types   []types.Type
}

// Clone returns a copy with an independent inferred cache map so lowering can
// query new interfaces without mutating the closure's cache.
func (w WorldCache) Clone() WorldCache {
	w.inferred = maps.Clone(w.inferred)
	return w
}

// HasExplicit reports whether the suite configured any explicit interface implementors.
func (w WorldCache) HasExplicit() bool {
	return len(w.explicit) > 0
}

// Lookup returns the candidate dynamic types of t and whether the suite listed them explicitly.
func (w *WorldCache) Lookup(t types.Type) ([]types.Type, bool) {
	t = types.Unalias(t)
	if key, ok := IdenticalKey(w.explicit, t); ok {
		return w.explicit[key], true
	}
	key, _ := IdenticalKey(w.inferred, t)
	entry := w.inferred[key]
	if entry.checked == len(w.candidates) {
		return entry.types, false
	}
	iface := t.Underlying().(*types.Interface)
	for _, candidate := range w.candidates[entry.checked:] {
		for _, impl := range []types.Type{candidate, types.NewPointer(candidate)} {
			if types.Implements(impl, iface) {
				entry.types = append(entry.types, impl)
			}
		}
	}
	slices.SortFunc(entry.types, func(a, b types.Type) int { return strings.Compare(a.String(), b.String()) })
	entry.checked = len(w.candidates)
	w.inferred[key] = entry
	return entry.types, false
}

// Implementors satisfies eval_order.WorldLookup, reporting known concrete
// implementors and whether unknown external implementors may exist.
func (w *WorldCache) Implementors(ty types.Type) ([]types.Type, bool) {
	world, configured := w.Lookup(ty)
	open, _ := WorldPolicy(world)
	t, _ := ty.Underlying().(*types.Interface)
	return world, !configured && (open || (t != nil && t.Empty()))
}

// WorldPolicy decides whether an interface candidate set stays open and whether it exceeded the bound.
func WorldPolicy(world []types.Type) (open bool, exceededLimit int) {
	if len(world) > maxImplementors {
		return true, maxImplementors
	}
	return len(world) == 0, 0
}

// MethodUses records selected interface method call sites per receiver interface type.
// Receiver identity matters for embedded methods and identical unnamed interfaces.
type MethodUses map[types.Type]map[int]*ast.SelectorExpr

// Sites returns the call sites for methods invoked on interface type t.
func (uses MethodUses) Sites(t types.Type) map[int]*ast.SelectorExpr {
	if key, ok := IdenticalKey(uses, types.Unalias(t)); ok {
		return uses[key]
	}
	return nil
}

// selectMethod records an interface method selection site, retaining the earliest source position.
func (uses MethodUses) selectMethod(sel *types.Selection, site *ast.SelectorExpr) {
	recv := types.Unalias(sel.Recv())
	sites := uses.Sites(recv)
	if sites == nil {
		sites = make(map[int]*ast.SelectorExpr)
		uses[recv] = sites
	}
	index := sel.Index()[len(sel.Index())-1]
	if prev := sites[index]; prev == nil || site.Pos() < prev.Pos() {
		sites[index] = site
	}
}
