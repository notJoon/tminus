package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/types"
	"io"

	"github.com/notJoon/tminus/internal/frontend"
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
			if only != "" && name != only {
				continue
			}
			row := struct {
				ID      string                  `json:"id"`
				Program *ircheck.CheckedProgram `json:"program,omitempty"`
				Error   string                  `json:"error,omitempty"`
			}{ID: name}
			prog, err := lower.LowerScan(pkg, f)
			if err == nil {
				row.Program, err = ircheck.Check(prog)
			}
			if err != nil {
				row.Error = err.Error()
			}
			if err := enc.Encode(row); err != nil {
				return err
			}
			count++
		}
	}
	if count == 0 {
		return fmt.Errorf("no exported function matched %q in %s", only, dir)
	}
	return nil
}
