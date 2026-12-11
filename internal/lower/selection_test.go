package lower_test

import (
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/lower"
)

func TestSelection(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/selection", nil)
	if err != nil {
		t.Fatal(err)
	}
	var files []string
	for _, f := range pkg.Files {
		files = append(files, pkg.Fset.File(f.Pos()).Name())
	}
	if fmt.Sprint(files) != "[testdata/selection/a.gno testdata/selection/b.go]" {
		t.Fatalf("files = %v", files)
	}
	spec := frontend.VerificationSpec{ID: "count", Steps: []frontend.CallStep{{Call: "Count"}}, Decls: []frontend.DeclSpec{{Name: "w", Type: "*Word"}}, Postconditions: []string{"true"}}
	suite := &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{spec}}
	sel, err := lower.Select(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, d := range sel.Decls {
		names = append(names, d.Name())
	}
	if fmt.Sprint(names) != "[Word derived seed init Count]" {
		t.Fatalf("selected %v", names)
	}
	if len(sel.InitOrder) != 2 || sel.InitOrder[0].Lhs[0].Name() != "seed" || sel.InitOrder[1].Lhs[0].Name() != "derived" {
		t.Fatalf("initializers %v", sel.InitOrder)
	}
	suite.Specs[0].SkipInit = true
	sel, err = lower.Select(pkg, suite)
	if err != nil || len(sel.Decls) != 4 || len(sel.InitOrder) != 2 {
		t.Fatalf("skip_init: %v %v", sel, err)
	}
	suite.Specs[0].Decls = nil
	suite.Specs[0].Steps[0].Call = "Simple"
	suite.SMTDefs = []string{"(define-sort I () Int)"}
	suite.Specs[0].SMTDefs = []string{"(define-fun one () I 1)"}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	defs := draft.Specs[0].SMTDefs
	if len(defs) != 2 || defs[0].Text != suite.SMTDefs[0] || defs[1].Text != suite.Specs[0].SMTDefs[0] || defs[0].Spec.Field != "suite.smt_defs[0]" || defs[1].Spec.Field != "smt_defs[0]" {
		t.Fatalf("defs = %v", defs)
	}
	suite.Specs[0].Steps[0].Call = "Unused"
	if _, err := lower.Lower(pkg, suite); err == nil || !strings.Contains(err.Error(), "testdata/selection/a.gno:16:17: unsupported Go statement") {
		t.Fatalf("lower Unused: %v", err)
	}
}

func TestPinnedUint256(t *testing.T) {
	dir, path := os.Getenv("GNO_DIR"), os.Getenv("TMINUS_UINT256_SPEC")
	if dir == "" || path == "" {
		t.Skip("set GNO_DIR and TMINUS_UINT256_SPEC")
	}
	head, err := exec.Command("git", "-C", dir, "rev-parse", "HEAD").Output()
	if err != nil || strings.TrimSpace(string(head)) != "6b2fedcdc1aeb7bbc4f99c3493cea309cddfd5fa" {
		t.Skip("requires pinned uint256 revision")
	}
	suite, err := frontend.LoadSuiteSpec(path)
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := suite.LoadPackage()
	if err != nil {
		t.Fatal(err)
	}
	if len(suite.Specs) != 23 || len(pkg.Files) != 8 {
		t.Fatalf("%d specs, %d files", len(suite.Specs), len(pkg.Files))
	}
	for _, spec := range suite.Specs {
		one := *suite
		one.Specs = []frontend.VerificationSpec{spec}
		selected, err := lower.Select(pkg, &one)
		if err != nil {
			t.Fatalf("%s: %v", spec.ID, err)
		}
		if spec.ID != "U256_BIT_Not" {
			continue
		}
		var names []string
		for _, obj := range selected.Decls {
			names = append(names, obj.Name())
		}
		if !slices.Equal(names, []string{"Not", "Uint"}) {
			t.Fatalf("Not selected %v", names)
		}
		_, err = lower.Lower(pkg, &one)
		if err != nil {
			t.Fatalf("Not lowering: %v", err)
		}
	}
}

func TestSelectTypedConstant(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/selection", nil)
	if err != nil {
		t.Fatal(err)
	}
	spec := frontend.VerificationSpec{ID: "constant", Steps: []frontend.CallStep{{Call: "Constant"}}}
	selected, err := lower.Select(pkg, &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{spec}})
	if err != nil {
		t.Fatal(err)
	}
	if len(selected.Decls) != 2 || selected.Decls[0].Name() != "Word" || selected.Decls[1].Name() != "Constant" {
		t.Fatalf("selected %v", selected.Decls)
	}
}

func TestUintNotGolden(t *testing.T) {
	dir := os.Getenv("GNO_DIR")
	if dir == "" {
		t.Skip("requires GNO_DIR")
	}
	head, err := exec.Command("git", "-C", dir, "rev-parse", "HEAD").Output()
	if err != nil || strings.TrimSpace(string(head)) != "6b2fedcdc1aeb7bbc4f99c3493cea309cddfd5fa" {
		t.Skip("requires pinned uint256 revision")
	}
	t.Chdir("../..")
	suite, err := frontend.LoadSuiteSpec("testdata/uint256/not.spec.json")
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := suite.LoadPackage()
	if err != nil {
		t.Fatal(err)
	}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	checkGolden(t, draft, "testdata/uint256/not.program.golden.json")
}
