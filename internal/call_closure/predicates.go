package call_closure

import (
	"fmt"
	"go/types"
	"maps"
	"slices"

	"github.com/notJoon/tminus/internal/spec"
)

// SpecSelection holds the resolved types, callees, predicates, and paths for one spec.Case.
type SpecSelection struct {
	DeclTypes   []types.Type
	StepCallees []*types.Func
	Pre, Post   []*spec.Predicate
	Contracts   map[*types.Func][]*spec.Predicate
	PostSymbols map[string]bool
	Paths       map[string]ResolvedPath
	Symbols     map[string]bool
	Reserved    map[string]bool // All predicate symbols, including contract-local binders.
}

func (s *selector) selectPredicates(c *spec.Case) (SpecSelection, error) {
	selected := SpecSelection{
		Paths:       map[string]ResolvedPath{},
		Symbols:     map[string]bool{},
		PostSymbols: map[string]bool{},
		Contracts:   map[*types.Func][]*spec.Predicate{},
	}
	parse := func(texts []string, refs map[string]bool) ([]*spec.Predicate, error) {
		var out []*spec.Predicate
		for _, text := range texts {
			pred, err := c.Predicate(text)
			if err != nil {
				return nil, fmt.Errorf("spec %s: %w", c.ID, err)
			}
			maps.Copy(refs, pred.Symbols)
			out = append(out, pred)
		}
		return out, nil
	}
	var err error
	selected.Pre, err = parse(c.Preconditions, selected.Symbols)
	if err != nil {
		return SpecSelection{}, err
	}
	posts := c.Postconditions
	if c.Outcome == spec.OutcomePanics {
		posts = append(slices.Clip(posts), "post_panicked")
	}
	selected.Post, err = parse(posts, selected.PostSymbols)
	if err != nil {
		return SpecSelection{}, err
	}
	maps.Copy(selected.Symbols, selected.PostSymbols)
	selected.Reserved = selected.Symbols
	if len(c.Contracts) == 0 {
		return selected, nil
	}
	selected.Reserved = maps.Clone(selected.Symbols)
	for _, name := range slices.Sorted(maps.Keys(c.Contracts)) {
		f := s.resolveContract(name)
		if f == nil {
			return SpecSelection{}, fmt.Errorf("spec %s: unknown contract function %q", c.ID, name)
		}
		s.contracts[name] = f
		selected.Contracts[f], err = parse(c.Contracts[name], selected.Reserved)
		if err != nil {
			return SpecSelection{}, err
		}
	}
	return selected, nil
}

// ValidateSupportedStep checks that a spec.Step is either a valid call step or a valid set_field step.
func ValidateSupportedStep(specID string, idx int, st *spec.Step) error {
	switch {
	case st.SetField != "" && st.FieldValue == "":
		return fmt.Errorf("spec %s steps[%d]: set_field requires field_value", specID, idx)
	case st.FieldValue != "" && st.SetField == "":
		return fmt.Errorf("spec %s steps[%d]: field_value requires set_field", specID, idx)
	case st.SetField != "" && (st.Call != "" || st.Receiver != "" || len(st.Args)+len(st.Returns) > 0):
		return fmt.Errorf("spec %s steps[%d]: set_field cannot include call operands", specID, idx)
	case st.Call == "" && st.SetField == "":
		return fmt.Errorf("spec %s steps[%d]: missing call target", specID, idx)
	default:
		return nil
	}
}
