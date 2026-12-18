package main

import (
	"encoding/json"
	"fmt"
	"io"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

func scanPackage(dir, only string, out io.Writer) error {
	pkg, err := frontend.LoadProduction(dir)
	if err != nil {
		return err
	}
	enc := json.NewEncoder(out)
	count := 0
	for _, f := range pkg.ExportedFuncs() {
		name := frontend.FuncName(f)
		if only != "" && name != only {
			continue
		}
		prog, err := lower.LowerFunc(pkg, f, lower.ModeScan)
		if err := writeProgramRow(enc, name, prog, err); err != nil {
			return err
		}
		count++
	}
	if count == 0 && only == "" {
		return fmt.Errorf("no exported functions in %s", dir)
	}
	return nil
}

func writeProgramRow(enc *json.Encoder, name string, prog *ir.Program, err error) error {
	row := struct {
		ID      string                  `json:"id"`
		Program *ircheck.CheckedProgram `json:"program,omitempty"`
		Error   string                  `json:"error,omitempty"`
	}{ID: name}
	if err == nil {
		row.Program, err = ircheck.Check(prog)
	}
	if err != nil {
		row.Error = err.Error()
	}
	return enc.Encode(row)
}
