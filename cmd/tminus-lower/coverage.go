package main

import (
	"encoding/json"
	"fmt"
	"go/types"
	"io"
	"regexp"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

var coverageLocation = regexp.MustCompile(`^(?:func [^:]+: )?.*?\.(?:go|gno):[0-9]+:[0-9]+: `)

type coverageRejection struct {
	Function string `json:"function"`
	Location string `json:"location"`
	Error    string `json:"error"`
}

type coverageCounts struct {
	Functions      int `json:"functions"`
	Lowered        int `json:"lowered"`
	HarnessLowered int `json:"harness_lowered"`
}

type pkgCoverageReport struct {
	Dir string `json:"dir"`
	coverageCounts
	Rejected []coverageRejection `json:"rejected,omitempty"`
}

func measureCoverage(dirs []string, out io.Writer) error {
	report := struct {
		coverageCounts
		Packages []pkgCoverageReport `json:"packages"`
		Reasons  map[string]int      `json:"reasons"`
	}{Reasons: map[string]int{}}

	for _, dir := range dirs {
		row, err := measurePackageCoverage(dir, report.Reasons)
		if err != nil {
			return err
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

func measurePackageCoverage(dir string, reasons map[string]int) (pkgCoverageReport, error) {
	pkg, harness, err := frontend.LoadCoverage(dir)
	if err != nil {
		return pkgCoverageReport{}, fmt.Errorf("coverage %s: %w", dir, err)
	}

	row := pkgCoverageReport{Dir: dir}
	for _, f := range pkg.Funcs() {
		row.Functions++
		if err := lowerAndCheck(pkg, f, lower.ModeFunction); err != nil {
			row.Rejected = append(row.Rejected, coverageRejection{
				Function: frontend.FuncName(f),
				Location: pkg.DeclPos(f).String(),
				Error:    err.Error(),
			})
			reasons[coverageLocation.ReplaceAllString(err.Error(), "")]++
			continue
		}
		row.Lowered++
		// The harness callee mode only adds rejections, so skip it for failures.
		if err := lowerAndCheck(harness, f, lower.ModeGoProofCallee); err == nil {
			row.HarnessLowered++
		}
	}
	return row, nil
}

func lowerAndCheck(pkg *frontend.Package, f *types.Func, mode lower.FuncMode) error {
	prog, err := lower.Func(pkg, f, mode)
	if err != nil {
		return err
	}
	_, err = ircheck.Validate(prog)
	return err
}
