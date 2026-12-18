package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/types"
	"io"
	"regexp"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

// Keep occurrence locations in the diagnostics, and group equal lowering errors
// across files and functions in the histogram.
var coverageLocation = regexp.MustCompile(`^(?:func [^:]+: )?.*?\.(?:go|gno):[0-9]+:[0-9]+: `)

func measureCoverage(dirs []string, out io.Writer) error {
	type rejection struct {
		Function string `json:"function"`
		Location string `json:"location"`
		Error    string `json:"error"`
	}
	type counts struct {
		Functions      int `json:"functions"`
		Lowered        int `json:"lowered"`
		HarnessLowered int `json:"harness_lowered"`
	}
	type pkgReport struct {
		Dir string `json:"dir"`
		counts
		Rejected []rejection `json:"rejected,omitempty"`
	}
	report := struct {
		counts
		Packages []pkgReport    `json:"packages"`
		Reasons  map[string]int `json:"reasons"`
	}{Reasons: map[string]int{}}
	for _, dir := range dirs {
		pkg, harness, err := frontend.LoadCoverage(dir)
		if err != nil {
			return fmt.Errorf("coverage %s: %w", dir, err)
		}
		row := pkgReport{Dir: dir}
		for _, file := range pkg.Files {
			for _, decl := range file.Decls {
				fd, ok := decl.(*ast.FuncDecl)
				if !ok {
					continue
				}
				f := pkg.Info.Defs[fd.Name].(*types.Func)
				row.Functions++
				prog, err := lower.LowerFunction(pkg, f)
				if err == nil {
					_, err = ircheck.Check(prog)
				}
				if err == nil {
					row.Lowered++
					// The harness callee mode only adds rejections, so skip it for failures.
					if prog, err := lower.LowerHarnessCallee(harness, f); err == nil {
						if _, err := ircheck.Check(prog); err == nil {
							row.HarnessLowered++
						}
					}
					continue
				}
				row.Rejected = append(row.Rejected, rejection{lower.LocalFuncName(f), pkg.Fset.PositionFor(fd.Pos(), false).String(), err.Error()})
				report.Reasons[coverageLocation.ReplaceAllString(err.Error(), "")]++
			}
		}
		report.Functions += row.Functions
		report.Lowered += row.Lowered
		report.HarnessLowered += row.HarnessLowered
		report.Packages = append(report.Packages, row)
	}
	enc := json.NewEncoder(out)
	enc.SetIndent("", "  ")
	return enc.Encode(report)
}
