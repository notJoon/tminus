package callclosure

import (
	"fmt"
	"go/types"
	"maps"
	"slices"

	"github.com/notJoon/tminus/internal/spec"
)

// SpecSelection holds the resolved types, callees, predicates, and paths for one spec.Case.
type SpecSelection struct {
	spec.Conditions
	DeclTypes   []types.Type
	StepCallees []*types.Func
	Contracts   map[*types.Func][]*spec.Predicate
	Paths       map[string]ResolvedPath
}

func (s *selector) selectPredicates(c *spec.Case) (SpecSelection, error) {
	conditions, contracts, err := c.Conditions()
	if err != nil {
		return SpecSelection{}, err
	}
	selected := SpecSelection{
		Conditions: conditions,
		Paths:      map[string]ResolvedPath{},
		Contracts:  map[*types.Func][]*spec.Predicate{},
	}
	for _, name := range slices.Sorted(maps.Keys(contracts)) {
		f := s.resolveContract(name)
		if f == nil {
			return SpecSelection{}, fmt.Errorf("spec %s: unknown contract function %q", c.ID, name)
		}
		s.contracts[name] = f
		selected.Contracts[f] = contracts[name]
	}
	return selected, nil
}
