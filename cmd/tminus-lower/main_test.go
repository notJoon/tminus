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

func TestKeepGoing(t *testing.T) {
	dir := t.TempDir()
	err := run([]string{"-spec", "../../testdata/migration/mixed.json", "-keep-going", "-out", dir}, io.Discard, io.Discard)
	if err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(filepath.Join(dir, "status.json"))
	if err != nil {
		t.Fatal(err)
	}
	var rows []lowerStatus
	if err := json.Unmarshal(raw, &rows); err != nil {
		t.Fatal(err)
	}
	if len(rows) != 2 || rows[0].ID != "Unused" || rows[0].Status != "unsupported" || !strings.Contains(rows[0].Message, "a.gno:") || rows[1].ID != "Simple" || rows[1].Status != "lowered" {
		t.Fatalf("%+v", rows)
	}
	if _, err := os.Stat(filepath.Join(dir, "1.program.json")); err != nil {
		t.Fatal(err)
	}
}

func TestKeepGoingLoadFailure(t *testing.T) {
	path := filepath.Join(t.TempDir(), "suite.json")
	if err := os.WriteFile(path, []byte(`{"package_dir":".","files":["missing.go"],"specs":[{"id":"first"},{"id":"second"}]}`), 0644); err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	if err := run([]string{"-spec", path, "-keep-going", "-out", dir}, io.Discard, io.Discard); err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(filepath.Join(dir, "status.json"))
	if err != nil {
		t.Fatal(err)
	}
	var rows []lowerStatus
	if err := json.Unmarshal(raw, &rows); err != nil {
		t.Fatal(err)
	}
	if len(rows) != 2 || rows[0].ID != "first" || rows[1].ID != "second" {
		t.Fatalf("%+v", rows)
	}
	for _, r := range rows {
		if r.Status != "unsupported" || r.Stage != "load" || r.Message == "" || r.Message != rows[0].Message {
			t.Fatalf("%+v", r)
		}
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
		if want == "" && message != "" || !strings.Contains(message, want) {
			t.Fatalf("want %q, got %q", want, message)
		}
	}
	const body = "func VerifyOther(){ defer func(){}() }; func VerifySample(x int){proof.Assume(Assert(x)); var c cell; c.X=x; proof.Assert(Assert(c.X))}"
	check(body, "")
	t.Setenv("GOFLAGS", "-tags=harness_tag")
	check(body, "undefined: unknown")
	t.Setenv("GOFLAGS", "")
	check("func VerifySample(){proof.Assert(true); proof.Assume(false)}", "Assume must precede")
	check("func VerifySample(x int){proof.Assert(true); x++}", "trailing Assert")
	check("func VerifySample(x int){ if x>0 {proof.Assert(true)} }", "straight-line")
	check("func helper(){proof.Assert(false)}; func VerifySample(){helper(); proof.Assert(true)}", "top-level verification statement")
	check("func VerifySample(){var c cell; proof.Assert(c.Removed == 0)}", "c.Removed undefined")
}
