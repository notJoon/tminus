package lower_test

import (
	"bytes"
	"flag"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

var update = flag.Bool("update", false, "rewrite lowered golden JSON")

func TestLowerExchangeGolden(t *testing.T) {
	dir := filepath.Join("..", "..", "testdata", "exchange")
	specPath := filepath.Join(dir, "exchange.spec.json")
	goldenPath := filepath.Join(dir, "exchange.program.golden.json")

	suite, err := frontend.LoadSuiteSpec(specPath)
	if err != nil {
		t.Fatalf("LoadSuiteSpec: %v", err)
	}
	pkg, err := frontend.Load(suite.PackageDir, suite.Files)
	if err != nil {
		t.Fatalf("Load: %v", err)
	}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		t.Fatalf("Lower: %v", err)
	}

	i := slices.IndexFunc(draft.Funcs, func(f ir.Func) bool { return f.Name == "Exchange" })
	if i < 0 {
		t.Fatal("missing lowered function Exchange")
	}
	exchFn := &draft.Funcs[i]
	if len(exchFn.Body) < 6 {
		t.Fatalf("Exchange body too short: %d stmts", len(exchFn.Body))
	}
	// Statements 0 and 1 initialize a and b, then statements 2..5 lower `a, b = b, a`
	// as two RHS Loads followed by two LHS Assigns.
	_, ok2 := exchFn.Body[2].(ir.Load)
	_, ok3 := exchFn.Body[3].(ir.Load)
	_, ok4 := exchFn.Body[4].(ir.Assign)
	_, ok5 := exchFn.Body[5].(ir.Assign)
	if !ok2 || !ok3 || !ok4 || !ok5 {
		t.Fatalf("parallel assignment did not lower to Load, Load, Assign, Assign: %#v", exchFn.Body[2:6])
	}

	checked, err := ircheck.Check(draft)
	if err != nil {
		t.Fatalf("ircheck.Check: %v", err)
	}
	var buf bytes.Buffer
	if err := checked.WriteJSON(&buf); err != nil {
		t.Fatalf("WriteJSON: %v", err)
	}
	got := buf.Bytes()

	if *update {
		if err := os.WriteFile(goldenPath, got, 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(goldenPath)
	if err != nil {
		t.Fatalf("read golden: %v", err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("lowered JSON differs from %s", goldenPath)
	}
}

func TestLowerRejectsUnsupportedSpecFeatures(t *testing.T) {
	dir := filepath.Join("..", "..", "testdata", "exchange")
	pkg, err := frontend.Load(dir, []string{"exchange.go"})
	if err != nil {
		t.Fatalf("Load: %v", err)
	}

	cases := []struct {
		name string
		spec frontend.VerificationSpec
	}{
		{"decls", frontend.VerificationSpec{ID: "bad_decl", Decls: []frontend.DeclSpec{{Name: "x", Type: "int"}}}},
		{"preconditions", frontend.VerificationSpec{ID: "bad_pre", Preconditions: []string{"true"}}},
		{"receiver", frontend.VerificationSpec{ID: "bad_recv", Steps: []frontend.CallStep{{Receiver: "r", Call: "Exchange"}}}},
		{"set_array_slot", frontend.VerificationSpec{ID: "bad_slot", Steps: []frontend.CallStep{{SetArraySlot: "xs", SlotIndex: "0", SlotValue: "1"}}}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tc.spec.Postconditions = []string{"true"}
			suite := &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{tc.spec}}
			if _, err := lower.Lower(pkg, suite); err == nil {
				t.Fatalf("expected error for unsupported feature %s", tc.name)
			}
		})
	}
}
