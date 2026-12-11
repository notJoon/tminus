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
