package main

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSpecID(t *testing.T) {
	path := "../../testdata/exchange/exchange.spec.json"
	var out strings.Builder
	err := run([]string{"-spec", path, "-spec-id", "Exchange_correct"}, &out, io.Discard)
	if err != nil || strings.Count(out.String(), `"harness":`) != 1 {
		t.Fatalf("single spec: %v", err)
	}
	err = run([]string{"-spec", path, "-spec-id", "missing"}, io.Discard, io.Discard)
	if err == nil || !strings.Contains(err.Error(), "unknown spec id") {
		t.Fatalf("missing spec: %v", err)
	}
}

func TestGroupedCasesMatchExplicitIR(t *testing.T) {
	dir := t.TempDir()
	pkg, err := filepath.Abs("../../testdata/structs")
	if err != nil {
		t.Fatal(err)
	}
	setup := `"decls":[{"name":"m","type":"*Links"},{"name":"a","type":"*Op"}],"steps":[{"call":"Link","args":["m","a","a"]}]`
	first := `"id":"unreachable","preconditions":["false"],"postconditions":["false"]`
	second := `"id":"aliased","observe":["m.A","m.B"],"postconditions":["(= post_m.A post_m.B)"]`
	lower := func(entries string) string {
		t.Helper()
		path := filepath.Join(dir, "suite.json")
		suite := fmt.Sprintf(`{"package_dir":%q,"specs":[%s]}`, pkg, entries)
		if err := os.WriteFile(path, []byte(suite), 0644); err != nil {
			t.Fatal(err)
		}
		var out strings.Builder
		if err := run([]string{"-spec", path}, &out, io.Discard); err != nil {
			t.Fatal(err)
		}
		return out.String()
	}
	explicit := fmt.Sprintf(`{%s,%s},{%s,%s}`, setup, first, setup, second)
	grouped := fmt.Sprintf(`{%s,"cases":[{%s},{%s}]}`, setup, first, second)
	if lower(explicit) != lower(grouped) {
		t.Fatal("grouping cases changed checked IR")
	}
}

func TestGoHarnessDiscoveryAndBoundaries(t *testing.T) {
	dir := t.TempDir()
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0644); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", fmt.Sprintf("module sample\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\nreplace github.com/notJoon/tminus => %q\n", root))
	write("source.go", "package sample\ntype cell struct { X int }; func Assert(x int) bool { return x > 0 }")
	write("ordinary_test.go", "package sample\nvar _ = unknown")
	write("tag_tminus_test.go", "//go:build harness_tag\n\npackage sample\nvar _ = unknown")
	write("external_tminus_test.go", "package sample_test\nvar _ = unknown")
	const imports = "package sample\nimport proof \"github.com/notJoon/tminus/tm\"\n"
	check := func(body, want string) {
		t.Helper()
		write("sample_tminus_test.go", imports+body)
		var out strings.Builder
		err := run([]string{"-harness", dir, "-spec-id", "VerifySample"}, &out, io.Discard)
		var message string
		if err != nil {
			message = err.Error()
		} else {
			var row struct{ ID, Error string }
			if err := json.Unmarshal([]byte(out.String()), &row); err != nil || row.ID != "VerifySample" {
				t.Fatalf("invalid harness row: %s", out.String())
			}
			message = row.Error
		}
		if strings.Contains(message, "write a VerifyXxx Go harness") {
			t.Errorf("unexpected scan guidance: %s", message)
		}
		if want == "" && message != "" || !strings.Contains(message, want) {
			t.Errorf("want %q, got %q", want, message)
		}
	}
	const body = "func VerifyOther(){ defer func(){}() }; func VerifySample(x int){proof.Assume(Assert(x)); var c cell; c.X=x; proof.Assert(Assert(c.X))}"
	check(body, "")
	check(`const verdict = "unsat"; func VerifySample(){proof.Expect(verdict); proof.Assert(true)}`, "")
	check(`func VerifySample(){proof.Expect("error"); proof.Assert(true)}`, "Expect requires")
	check(`func VerifySample(v string){proof.Expect(v); proof.Assert(true)}`, "constant string")
	check(`func VerifySample(){proof.Expect("sat"); proof.Expect("unsat"); proof.Assert(true)}`, "first harness statement")
	check(`func VerifySample(){proof.Assume(true); proof.Expect("sat"); proof.Assert(true)}`, "first harness statement")
	t.Setenv("GOFLAGS", "-tags=harness_tag")
	check(body, "undefined: unknown")
	t.Setenv("GOFLAGS", "")
	check("func VerifySample(){proof.Assert(true); proof.Assume(false)}", "Assume must precede")
	check("func VerifySample(x int){proof.Assert(true); x++}", "")
	check("func VerifySample(x int){ if x>0 {proof.Assert(true)} }", "")
	check("func helper(){proof.Assert(false)}; func VerifySample(){helper(); proof.Assert(true)}", "top-level verification statement")
	check("func VerifySample(){proof.LoopFuel(-1); proof.Assert(true)}", "invalid LoopFuel")
	check("func VerifySample(n int){proof.LoopFuel(n); proof.Assert(true)}", "leading constant")
	check("func VerifySample(){proof.LoopFuel(2); proof.LoopFuel(3); proof.Assert(true)}", "leading constant")
	check("func VerifySample(x int){if x>0 {proof.Assume(false)}; proof.Assert(true)}", "leading harness statement")
	check("func VerifySample(a, b *cell){proof.Assert(a==b)}", "func VerifySample: sample_tminus_test.go:3:22: symbolic pointer inputs a and b point to sample.cell, which is not a scalar type")
	check("func VerifySample(a *int, b *bool){proof.Assert(true)}", "symbolic pointer inputs a and b must point to the same scalar type (a points to int, b points to bool)")
	check("func VerifySample(s []cell){proof.Assert(true)}", "slices are not symbolic inputs")
	check("func VerifySample(s []int){proof.Assert(len(s)>=0)}", "func VerifySample: sample_tminus_test.go:3:19: unsupported symbolic input s ([]int)")
	check(`import "errors"
func VerifySample(){ err := errors.New("x"); proof.Assert(err.Error() != "") }`, "opaque errors do not model Error")
	check("var table=map[int]int{1:2}; func write(){table[1]=3}; func VerifySample(){proof.Assert(table[1]==2)}", "package variable")
	check(`import "errors"
type marked interface{ Marker(); Unwrap() error }
type tagged struct{}
func (tagged) Marker() {}
func (tagged) Unwrap() error { return nil }
func VerifySample(){ var v marked = tagged{}; _, ok := v.(interface{Unwrap() error}); proof.Assert(ok && errors.New("x") != nil) }`, "")
	check(`import "errors"
type Local int
func VerifySample(){ var v any = Local(1); _ = errors.New("x"); _, ok := v.(interface{Unwrap() error}); proof.Assert(!ok) }`, "")
	check(`import "fmt"
type Local int
func VerifySample(){ var v any = Local(1); _ = fmt.Errorf("%w", fmt.Errorf("inner")); _, ok := v.(interface{Unwrap() error}); proof.Assert(!ok) }`, "opaque errors do not model Unwrap")
	check(`import "fmt"
func VerifySample(){ var v any = fmt.Errorf("literal %%w"); _, ok := v.(interface{Unwrap() error}); proof.Assert(!ok) }`, "")
	check(`import "fmt"
func VerifySample(){ var err any = fmt.Errorf("disk %d%5% writable", 95); _, ok := err.(interface{Unwrap() error}); proof.Assert(!ok) }`, "")
	for _, args := range []string{`"%]%w", 1`, `"%*+%w", 1, 2`} {
		check(`import ("fmt"; "errors")
func VerifySample(){ var err any = fmt.Errorf(`+args+`, errors.New("x")); _, ok := err.(interface{Unwrap() error}); proof.Assert(!ok) }`, "opaque errors do not model Unwrap")
	}
	check(`import "fmt"
func VerifySample(format string){ var v any = fmt.Errorf(format, fmt.Errorf("inner")); _, ok := v.(interface{Unwrap() error}); proof.Assert(!ok) }`, "opaque errors do not model Unwrap")
	for _, result := range []string{"error", "[]error"} {
		check(`import "fmt"
func VerifySample(){ err := fmt.Errorf("wrapped: %w", fmt.Errorf("inner")); _, ok := err.(interface{Unwrap() `+result+`}); proof.Assert(ok) }`, "opaque errors do not model Unwrap")
	}
	check("func VerifySample(){var c cell; proof.Assert(c.Removed == 0)}", "c.Removed undefined")
}
