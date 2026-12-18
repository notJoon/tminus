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

func scanPackage(dir, only string, list bool, out io.Writer) error {
	pkg, err := frontend.LoadProduction(dir)
	if err != nil {
		return err
	}
	roots := pkg.ExportedFuncs()
	if list {
		return listNames(roots, out)
	}
	enc := json.NewEncoder(out)
	count := 0
	for _, f := range roots {
		name := frontend.FuncName(f)
		if only != "" && name != only {
			continue
		}
		prog, err := lower.Func(pkg, f, lower.ModeScan)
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
		ID      string           `json:"id"`
		Program *ircheck.Program `json:"program,omitempty"`
		Error   string           `json:"error,omitempty"`
	}{ID: name}
	if err == nil {
		row.Program, err = ircheck.Validate(prog)
	}
	if err != nil {
		row.Error = err.Error()
	}
	return enc.Encode(row)
}
