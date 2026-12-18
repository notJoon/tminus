package lower

import (
	"go/types"
	"os"
	"path/filepath"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
)

func TestTableInfoOnlyForReaders(t *testing.T) {
	dir := t.TempDir()
	const src = `package sample
var table = map[int]int{1:7}
func read[T ~int](x T) int { return table[int(x)] }
func id[T ~int](x T) T { return x }
func Run(x int) int { return table[x] + read(x) + id(x) }`
	for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	root := pkg.Pkg.Scope().Lookup("Run").(*types.Func)
	sel, err := selectRoots(pkg, &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{{ID: "Run"}}}, root, rootNone)
	if err != nil {
		t.Fatal(err)
	}
	lit := sel.tables[pkg.Pkg.Scope().Lookup("table")]
	if lit == nil || len(sel.contexts) != 2 {
		t.Fatal("expected one table and two specializations")
	}
	for fn, ctx := range sel.contexts {
		if got := ctx.Info.TypeOf(lit) != nil; got != (fn.Name() == "read[int]") {
			t.Errorf("%s has table info = %t", fn.Name(), got)
		}
	}
}
