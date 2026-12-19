package lower

import (
	"bytes"
	"errors"
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
)

func TestModeledBodyError(t *testing.T) {
	const invalidArgument = "import \"strconv\"\nfunc helper(x int) { strconv.FormatBool(complex(float64(x), 1) == 0) }\nfunc VerifyCase() { helper(0) }"
	for _, tc := range []struct {
		name, src, want string
		unsupported     bool
		mode            FuncMode
	}{
		{"external", "import \"strconv\"\nfunc VerifyCase(x int) { _ = strconv.Itoa(x) }", "sample.go:3:30: Go harness requires a modeled body for strconv.Itoa", true, ModeGoProof},
		{"loop condition", "import \"strconv\"\nfunc helper(x int) { for strconv.Itoa(x) == \"\" { break } }\nfunc VerifyCase() { helper(0) }", "Go harness requires a modeled body for strconv.Itoa", true, ModeGoProof},
		{"deferred external", "import \"strconv\"\nfunc helper() { defer strconv.Itoa(0) }\nfunc VerifyCase() { helper() }", "Go harness requires a modeled body for strconv.Itoa", true, ModeGoProof},
		{"argument error", invalidArgument, "complex", false, ModeGoProof},
		{"function argument error", invalidArgument, "complex", false, ModeFunction},
		{"scan argument error", invalidArgument, "complex", false, ModeScan},
		{"type", "func VerifyCase() { var x int = false; _ = x }", "cannot use false", false, ModeGoProof},
		{"harness", "func VerifyCase() int { return 1 }", "harness must not return values", false, ModeGoProof},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": "package sample\n" + tc.src} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
					t.Fatal(err)
				}
			}
			pkg, err := frontend.Load(dir, nil)
			if err == nil {
				_, err = Func(pkg, pkg.Pkg.Scope().Lookup("VerifyCase").(*types.Func), tc.mode)
			}
			var unsupported *unsupportedError
			if err == nil || !strings.Contains(err.Error(), tc.want) || errors.As(fmt.Errorf("lower: %w", err), &unsupported) != tc.unsupported {
				t.Fatalf("unexpected error: %v", err)
			}
		})
	}
}

func TestUnsupportedCallModes(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/unsupported", nil)
	if err != nil {
		t.Fatal(err)
	}
	f := pkg.Pkg.Scope().Lookup("discard").(*types.Func)
	for _, mode := range []FuncMode{ModeFunction, ModeScan, ModeGoProofCallee} {
		prog, err := Func(pkg, f, mode)
		if mode == ModeGoProofCallee {
			var unsupported *unsupportedError
			if !errors.As(err, &unsupported) || unsupported.reason != "Go harness requires a modeled body for strconv.Itoa" {
				t.Fatalf("mode %v: %v", mode, err)
			}
			continue
		}
		if err != nil {
			t.Fatal(err)
		}
		checked, err := ircheck.Validate(prog)
		if err != nil {
			t.Fatal(err)
		}
		wire, err := checked.MarshalJSON()
		if err != nil || !bytes.Contains(wire, []byte(`"extern"`)) {
			t.Fatalf("mode %v: expected external call, err=%v", mode, err)
		}
	}
}

func TestUnsupportedCallDeterminism(t *testing.T) {
	pkg, roots, err := frontend.LoadGoProofs("../../testdata/unsupported", "")
	if err != nil {
		t.Fatal(err)
	}
	for _, root := range roots {
		t.Run(root.Name(), func(t *testing.T) {
			var previous []byte
			for range 2 {
				prog, err := Func(pkg, root, ModeGoProof)
				if err != nil {
					t.Fatal(err)
				}
				checked, err := ircheck.Validate(prog)
				if err != nil {
					t.Fatal(err)
				}
				wire, err := checked.MarshalJSON()
				if err != nil {
					t.Fatal(err)
				}
				if previous != nil && !bytes.Equal(previous, wire) {
					t.Fatalf("%s: lowering changed on second run", root.Name())
				}
				previous = wire
			}

		})
	}
}

func TestPremiseRequiresModeledDependencies(t *testing.T) {
	pkg, roots, err := frontend.LoadGoProofs("../../testdata/unsupported/testdata/diagnostics/premise", "VerifyPredicate")
	if err != nil {
		t.Fatal(err)
	}
	_, err = Func(pkg, roots[0], ModeGoProof)
	var unsupported *unsupportedError
	if !errors.As(err, &unsupported) || !strings.Contains(unsupported.reason, "strconv.Itoa") {
		t.Fatalf("expected unmodeled premise call, got %v", err)
	}
}

func TestUnsupportedSkipsParameterBoxing(t *testing.T) {
	pkg, roots, err := frontend.LoadGoProofs("../../testdata/unsupported", "VerifySkippedBoxing")
	if err != nil {
		t.Fatal(err)
	}
	f := pkg.Pkg.Scope().Lookup("write").(*types.Func)
	if _, err := Func(pkg, f, ModeFunction); err == nil || !strings.Contains(err.Error(), "boxed type outside configured implementors") {
		t.Fatalf("expected parameter boxing to fail, got %v", err)
	}
	prog, err := Func(pkg, roots[0], ModeGoProof)
	if err != nil {
		t.Fatal(err)
	}
	checked, err := ircheck.Validate(prog)
	if err != nil {
		t.Fatal(err)
	}
	wire, err := checked.MarshalJSON()
	if err != nil || !bytes.Contains(wire, []byte(`"unsupported"`)) {
		t.Fatalf("expected unsupported trap, err=%v", err)
	}
}
