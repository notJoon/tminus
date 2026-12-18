package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/types"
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
	for _, file := range pkg.Files {
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || !fd.Name.IsExported() {
				continue
			}
			f := pkg.Info.Defs[fd.Name].(*types.Func)
			name := lower.LocalFuncName(f)
			// Method names are receiver-qualified, so this also checks receiver visibility.
			if !ast.IsExported(name) || only != "" && name != only {
				continue
			}
			prog, err := lower.LowerScan(pkg, f)
			if err := writeProgramRow(enc, name, prog, err); err != nil {
				return err
			}
			count++
		}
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
