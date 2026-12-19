package callsbits

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/spec"
)

func loadClaims(t *testing.T) map[string]spec.Case {
	t.Helper()
	suite, err := spec.Load("../../../testdata/callsbits/callsbits.spec.json")
	if err != nil {
		t.Fatal(err)
	}
	claims := make(map[string]spec.Case)
	for _, s := range suite.Specs {
		claims[s.ID] = s
	}
	return claims
}

func equality(name, value string) string {
	if n, negative := strings.CutPrefix(value, "-"); negative {
		value = "(- " + n + ")"
	}
	return "(= " + name + " " + value + ")"
}

func checkClaim(t *testing.T, s spec.Case, id, call, inputs, returns string, expect ir.Expect, post ...string) {
	t.Helper()
	if s.ID != id || len(s.Steps) != 1 {
		t.Fatalf("%s: expected one call", id)
	}
	var args, pre []string
	for _, input := range strings.Fields(inputs) {
		name, value, bound := strings.Cut(input, "=")
		args = append(args, name)
		if bound {
			pre = append(pre, equality("pre_"+name, value))
		}
	}
	if call == "ConditionalCallSequence" {
		pre = []string{"pre_b"}
		if inputs == "b=false" {
			pre[0] = "(not pre_b)"
		}
	}
	step := s.Steps[0]
	if step.Call != call || !slices.Equal(step.Args, args) || !slices.Equal(step.Returns, strings.Fields(returns)) {
		t.Errorf("%s: got call %+v, want %s(%v) returning %s", id, step, call, args, returns)
	}
	if !slices.Equal(s.Preconditions, pre) || !slices.Equal(s.Postconditions, post) || s.Expect != expect {
		t.Errorf("%s: got pre %v, post %v, expect %s; want pre %v, post %v, expect %s", id, s.Preconditions, s.Postconditions, s.Expect, pre, post, expect)
	}
}

func values(v ...any) string { return strings.TrimSpace(fmt.Sprintln(v...)) }

func TestNativeClaims(t *testing.T) {
	claims := loadClaims(t)
	const max = ^uint64(0)
	for _, tc := range []struct {
		id, call, inputs, returns, got, want string
	}{
		{"Sequence0", "Sequence", "x0=true", "a", values(Sequence(true)), "12"},
		{"Sequence1", "Sequence", "x0=false", "a", values(Sequence(false)), "0"},
		{"ReadAroundCall2", "ReadAroundCall", "", "a", values(ReadAroundCall()), "1"},
		{"SimpleSequenceCall3", "SimpleSequenceCall", "", "a", values(SimpleSequenceCall()), "15"},
		{"PointerRead4", "PointerRead", "x0", "a", values(PointerRead(&Cell{})), "5"},
		{"Multiple5", "Multiple", "", "a", values(Multiple()), "4"},
		{"Logic6", "Logic", "x0=13 x1=6", "a", values(Logic(13, 6)), "9"},
		{"Shift7", "Shift", "x0=-65 x1=2", "a", values(Shift(-65, 2)), "-17"},
		{"Shift8", "Shift", "x0=-65 x1=8", "a", values(Shift(-65, 8)), "-1"},
		{"Wide9", "Wide", "x0=129 x1=256", "a", values(Wide(129, 256)), "0"},
		{"Add10", "Add", "x0=18446744073709551615 x1=1 x2=0", "a b", values(Add(max, 1, 0)), "0 1"},
		{"Add11", "Add", "x0=18446744073709551615 x1=18446744073709551615 x2=1", "a b", values(Add(max, max, 1)), "18446744073709551615 1"},
		{"Sub12", "Sub", "x0=0 x1=1 x2=0", "a b", values(Sub(0, 1, 0)), "18446744073709551615 1"},
		{"Sub13", "Sub", "x0=0 x1=18446744073709551615 x2=1", "a b", values(Sub(0, max, 1)), "0 1"},
		{"Mul14", "Mul", "x0=18446744073709551615 x1=18446744073709551615", "a b", values(Mul(max, max)), "18446744073709551614 1"},
		{"Length15", "Length", "x0=0", "a b", values(Length(0)), "0 64"},
		{"Length16", "Length", "x0=18446744073709551615", "a b", values(Length(max)), "64 0"},
		{"Div17", "Div", "x0=1 x1=0 x2=2", "a b", values(Div(1, 0, 2)), "9223372036854775808 0"},
		{"Div3218", "Div32", "x0=1 x1=0 x2=2", "a b", values(Div32(1, 0, 2)), "2147483648 0"},
		{"WordMethod", "WordMethod", "", "r", values(WordMethod()), "6"},
		{"Operators", "Operators", "x=13 y=6", "a b c d", values(Operators(13, 6)), "4 15 11 9"},
		{"ConstantCount", "ConstantCount", "x=-7", "r", values(ConstantCount(-7)), "-1"},
		{"ShiftLiteral", "Shift", "-65 2", "a", values(Shift(-65, 2)), "-17"},
		{"AddLiteral", "Add", "18446744073709551615 1 0", "a b", values(Add(max, 1, 0)), "0 1"},
		{"Conditional", "ConditionalCallSequence", "b=true", "r", values(ConditionalCallSequence(true)), "102 112 122"},
		{"ConditionalFalse", "ConditionalCallSequence", "b=false", "r", values(ConditionalCallSequence(false)), "0"},
	} {
		t.Run(tc.id, func(t *testing.T) {
			check := func(suffix string, expect ir.Expect, post ...string) {
				t.Helper()
				id := tc.id + suffix
				checkClaim(t, claims[id], id, tc.call, tc.inputs, tc.returns, expect, post...)
			}
			want := strings.Fields(tc.want)
			if tc.id == "Conditional" {
				if !slices.Contains(want, tc.got) {
					t.Errorf("Go returned %s, want one of %v", tc.got, want)
				}
				var alternatives []string
				for _, value := range want {
					eq := equality("post_r", value)
					alternatives = append(alternatives, eq)
					check("_exclude_"+value, "sat", "(not "+eq+")")
				}
				check("_correct", "unsat", "(or "+strings.Join(alternatives, " ")+")")
				return
			}
			if tc.got != tc.want {
				t.Errorf("Go returned %s, want %s", tc.got, tc.want)
			}
			var post []string
			for i, name := range strings.Fields(tc.returns) {
				post = append(post, equality("post_"+name, want[i]))
			}
			check("_correct", "unsat", post...)
			wrong := "(not " + post[0] + ")"
			switch tc.id {
			case "WordMethod", "Operators":
				wrong = "(not (and " + strings.Join(post, " ") + "))"
			case "ConstantCount":
				wrong = "(= post_r 0)"
			}
			check("_wrong", "sat", wrong)
		})
	}
}

func TestPanicOracle(t *testing.T) {
	claims := loadClaims(t)
	for _, tc := range []struct {
		call, inputs, returns string
		run                   func()
	}{
		{"NilRead", "", "", func() { NilRead() }},
		{"Shift", "x0=-65 x1=-1", "a", func() { Shift(-65, -1) }},
		{"Div", "x0=5 x1=0 x2=0", "a b", func() { Div(5, 0, 0) }},
		{"Div32", "x0=1 x1=0 x2=1", "a b", func() { Div32(1, 0, 1) }},
	} {
		t.Run(tc.call, func(t *testing.T) {
			id := tc.call + "_trap"
			checkClaim(t, claims[id], id, tc.call, tc.inputs, tc.returns, "sat", "true")
			defer func() {
				if recover() == nil {
					t.Fatal("expected panic")
				}
			}()
			tc.run()
		})
	}
	// The verifier checks the carry precondition even though bits.Add64 returns normally for carry 2.
	checkClaim(t, claims["Add_trap"], "Add_trap", "Add", "x0=18446744073709551615 x1=1 x2=2", "a b", "sat", "true")
}
