package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestCoverageCountsBodiesIndependentlyOfScanInputs(t *testing.T) {
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "dep"), 0755); err != nil {
		t.Fatal(err)
	}
	files := map[string]string{
		"dep/dep.go": "package dep\nfunc Local(x int) int { return x + 1 }\n",
		"calls.go": `package sample
import "sample/dep"
import "strconv"
func Local(x int) int { return dep.Local(x) }
func External(x int) string { return strconv.Itoa(x) }
func Wrapper(x int) string { return External(x) }
`,
		"go.mod":    "module sample\ngo 1.27.0\n",
		"p.go":      "package sample\nfunc Public(s []int) int {return private()}\nfunc private() int{return 2}\nfunc init(){}\nfunc init(){}\n",
		"p_test.go": "package sample\nfunc ignored(){}",
	}
	for name, source := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	var out bytes.Buffer
	if err := measureCoverage([]string{dir}, &out); err != nil {
		t.Fatal(err)
	}
	var report struct {
		Functions, Lowered int
		HarnessLowered     int `json:"harness_lowered"`
		Packages           []struct {
			HarnessLowered int `json:"harness_lowered"`
			Rejected       []struct{ Location string }
		}
		Reasons map[string]int
	}
	if err := json.Unmarshal(out.Bytes(), &report); err != nil {
		t.Fatal(err)
	}
	if report.Functions != 7 || report.Lowered != 5 || report.HarnessLowered != 3 ||
		len(report.Packages) != 1 || report.Packages[0].HarnessLowered != 3 || report.Reasons["package init functions are not supported yet"] != 2 {
		t.Fatalf("unexpected coverage: %s", out.Bytes())
	}
	// Locations point at the func keyword, not the function name.
	if !slices.ContainsFunc(report.Packages[0].Rejected, func(r struct{ Location string }) bool {
		return strings.HasSuffix(r.Location, "p.go:4:1")
	}) {
		t.Fatalf("missing func keyword location: %s", out.Bytes())
	}
}
