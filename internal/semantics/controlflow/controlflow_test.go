package controlflow

import (
	"fmt"
	"slices"
	"testing"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
)

func TestNativeClaims(t *testing.T) {
	suite, err := spec.Load("../../../testdata/controlflow/controlflow.spec.json")
	if err != nil {
		t.Fatal(err)
	}
	byID := map[string]spec.Case{}
	for _, s := range suite.Specs {
		byID[s.ID] = s
	}
	for _, tc := range []struct {
		name    string
		fn      func(int) int
		x, want int
	}{
		{"Write", func(x int) int { return Write(x, new(Cell), new(Cell)) }, 1, 33},
		{"Abs", Abs, -3, 3},
		{"Chain", Chain, 1, 5},
		{"SwitchOrder", SwitchOrder, 1, 1},
		{"Tagless", Tagless, 0, 4},
		{"Skip", Skip, 0, 1},
		{"Local", Local, 5, 4},
		{"Short", Short, 0, 0},
		{"Either", Either, 0, 1},
		{"Eager", Eager, 3, 1},
		{"Branch", Branch, 1, 5},
	} {
		if got := tc.fn(tc.x); got != tc.want {
			t.Errorf("%s(%d) = %d, want %d", tc.name, tc.x, got, tc.want)
		}
		x := fmt.Sprint(tc.x)
		if tc.x < 0 {
			x = fmt.Sprintf("(- %d)", -tc.x)
		}
		for i, suffix := range []string{"_correct", "_wrong"} {
			id := tc.name + suffix
			s, ok := byID[id]
			if !ok || len(s.Steps) != 1 {
				t.Fatalf("missing call for %s", id)
			}
			step := s.Steps[0]
			args := []string{"x"}
			if tc.name == "Write" {
				args = append(args, "a", "b")
			}
			if step.Call != tc.name || !slices.Equal(step.Args, args) || !slices.Equal(step.Returns, []string{"r"}) {
				t.Errorf("%s: unexpected call %+v", id, step)
			}
			if !slices.Equal(s.Preconditions, []string{"(= pre_x " + x + ")"}) || !slices.Equal(s.Postconditions, []string{fmt.Sprintf("(= post_r %d)", tc.want+i)}) || s.Expect != []ir.Expect{ir.ExpectUnsat, ir.ExpectSat}[i] {
				t.Errorf("%s disagrees with Go oracle", id)
			}
		}
	}
}

func TestZeroDivisorPanics(t *testing.T) {
	for name, fn := range map[string]func(int) int{"Eager": Eager, "Branch": Branch} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if recover() == nil {
					t.Fatal("returned with zero divisor")
				}
			}()
			fn(0)
		})
	}
}
