package frontend

import "testing"

func TestValidateSMTIdent(t *testing.T) {
	for name, valid := range map[string]bool{
		"é": false, "x#1": false,
		"aZ09~!@$%^&*_-+=<>.?/": true, "": false, "9x": false,
		"x y": false, "(x)": false, "x;y": false, "x\"y": false, "x|y": false,
	} {
		if err := validateSMTIdent(name); (err == nil) != valid {
			t.Errorf("validateSMTIdent(%q) = %v, want valid=%t", name, err, valid)
		}
	}
}

func TestValidateSpecExpect(t *testing.T) {
	for expect, valid := range map[string]bool{
		"": true, "sat": true, "unsat": true, "error": true, "vacuous": true,
		"unknown": false, "timeout": false, "typo": false,
	} {
		spec := VerificationSpec{ID: "S", Expect: expect}
		err := validateSpec(&spec)
		if (err == nil) != valid {
			t.Errorf("validateSpec(expect=%q) = %v, want valid=%t", expect, err, valid)
		}
	}
}

func TestValidateSpecAcceptsPrefixedKeywordNames(t *testing.T) {
	spec := VerificationSpec{
		Decls: []DeclSpec{{Name: "eval", Type: "int"}},
		Steps: []CallStep{{Call: "Quotient", Args: []string{"eval"}, Returns: []string{"echo"}}},
	}
	if err := validateSpec(&spec); err != nil {
		t.Fatal(err)
	}
}

func TestPredicateQuotedTokens(t *testing.T) {
	const text = "  (= |a \"b\"| \"post_x\"\"quote\" |pre_a|)"
	var spec VerificationSpec
	p, err := spec.Predicate(text)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Symbols) != 3 || !p.Symbols["="] || !p.Symbols[`a "b"`] || !p.Symbols["pre_a"] {
		t.Fatalf("symbols = %v", p.Symbols)
	}
	if len(p.Literals) != 1 {
		t.Fatalf("literals = %v", p.Literals)
	}
	lit := p.Literals[0]
	if lit.Value != `post_x"quote` || text[lit.Start:lit.End] != `"post_x""quote"` {
		t.Fatalf("literal = %+v", lit)
	}
}
