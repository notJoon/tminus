package main

import (
	"io"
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
