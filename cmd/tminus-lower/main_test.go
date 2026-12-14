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
