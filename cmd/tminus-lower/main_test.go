package main

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRunRejectsEmptySuite(t *testing.T) {
	badSpec := filepath.Join(t.TempDir(), "empty.spec.json")
	if err := os.WriteFile(badSpec, []byte(`{"suite_name":"empty","package_dir":".","specs":[]}`), 0644); err != nil {
		t.Fatal(err)
	}
	err := run([]string{"-spec", badSpec}, io.Discard, io.Discard)
	if err == nil || !strings.Contains(err.Error(), "suite specs must not be empty") {
		t.Fatalf("expected empty suite rejection, got %v", err)
	}
}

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
