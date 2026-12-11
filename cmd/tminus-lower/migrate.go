package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

type lowerStatus struct {
	ID      string `json:"id"`
	Status  string `json:"status"`
	Stage   string `json:"stage"`
	Message string `json:"message"`
}

func lowerEach(suite *frontend.SuiteSpec, path, dir string, loadErr error) error {
	if err := os.MkdirAll(dir, 0755); err != nil {
		return err
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return err
	}
	if len(entries) > 0 {
		return fmt.Errorf("output directory must be empty: %s", dir)
	}
	rows := make([]lowerStatus, 0, len(suite.Specs))
	var pkg *frontend.TypedPackage
	if loadErr == nil {
		pkg, loadErr = suite.LoadPackage()
	}
	for i, spec := range suite.Specs {
		row := lowerStatus{ID: spec.ID, Stage: "load", Status: "unsupported"}
		if loadErr != nil {
			row.Message = loadErr.Error()
		} else {
			one := *suite
			one.Specs = suite.Specs[i : i+1]
			checked, stage, err := checkOne(pkg, &one)
			row.Stage = stage
			if err != nil {
				row.Message = fmt.Sprintf("%s [%s]: %v", path, spec.ID, err)
				if stage == "check" || stage == "load" {
					row.Status = "error"
				}
			} else {
				raw, err := checked.MarshalJSON()
				if err != nil {
					return err
				}
				if err = os.WriteFile(filepath.Join(dir, fmt.Sprintf("%d.program.json", i)), raw, 0644); err != nil {
					return err
				}
				row.Status = "lowered"
			}
		}
		rows = append(rows, row)
	}
	raw, err := json.MarshalIndent(rows, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(dir, "status.json"), append(raw, '\n'), 0644)
}

func checkOne(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (*ircheck.CheckedProgram, string, error) {
	if err := frontend.ValidateSuite(suite); err != nil {
		return nil, "load", err
	}
	sel, err := lower.Select(pkg, suite)
	if err != nil {
		return nil, "select", err
	}
	draft, err := lower.LowerSelected(pkg, suite, sel)
	if err != nil {
		return nil, "lower", err
	}
	checked, err := ircheck.Check(draft)
	return checked, "check", err
}
