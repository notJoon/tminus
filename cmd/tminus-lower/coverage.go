package main

import (
	"encoding/json"
	"fmt"
	"io"
	"regexp"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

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
		for _, f := range pkg.Funcs() {
			row.Functions++
			prog, err := lower.LowerFunc(pkg, f, lower.ModeFunction)
			if err == nil {
				_, err = ircheck.Check(prog)
			}
			if err == nil {
				row.Lowered++
				// The harness callee mode only adds rejections, so skip it for failures.
				if prog, err := lower.LowerFunc(harness, f, lower.ModeGoProofCallee); err == nil {
					if _, err := ircheck.Check(prog); err == nil {
						row.HarnessLowered++
					}
				}
				continue
			}
			row.Rejected = append(row.Rejected, rejection{frontend.FuncName(f), pkg.PosOf(f).String(), err.Error()})
			report.Reasons[coverageLocation.ReplaceAllString(err.Error(), "")]++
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
