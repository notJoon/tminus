package lower

import (
	"bytes"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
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
	sel, err := callclosure.BuildFunc(pkg, root, false)
	if err != nil {
		t.Fatal(err)
	}
	lit := sel.Table(pkg.Pkg.Scope().Lookup("table"))
	if lit == nil {
		t.Fatal("expected one constant table")
	}
	specializations := 0
	for _, obj := range sel.Decls {
		if ctx := sel.Context(obj); ctx != nil {
			specializations++
			if got := ctx.Info.TypeOf(lit) != nil; got != (obj.Name() == "read[int]") {
				t.Errorf("%s has table info = %t", obj.Name(), got)
			}
		}
	}
	if specializations != 2 {
		t.Fatalf("expected two specializations, got %d", specializations)
	}
}

func TestLocalNamedGenericDeterminism(t *testing.T) {
	dir := t.TempDir()
	const src = `package sample
func id[T any](x T) T { return x }
func first() int {
	type item struct{ v int }
	return id(item{1}).v
}
func second() int {
	type item struct{ v int }
	return id(item{2}).v
}
func Run() int { return first() + second() }
`
	for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}

	run := pkg.Pkg.Scope().Lookup("Run").(*types.Func)
	var baseline []byte
	for range 8 {
		prog, err := Func(pkg, run, ModeFunction)
		if err != nil {
			t.Fatal(err)
		}
		checked, err := ircheck.Validate(prog)
		if err != nil {
			t.Fatal(err)
		}
		var buf bytes.Buffer
		if err := checked.WriteJSON(&buf); err != nil {
			t.Fatal(err)
		}
		if baseline == nil {
			baseline = buf.Bytes()
		} else if !bytes.Equal(baseline, buf.Bytes()) {
			t.Fatal("nondeterministic lowered IR for same-named function-local generic type args")
		}
	}
}

func TestOpaqueErrorsKeepErrorInterfaceOpenAndRejectErrorMethod(t *testing.T) {
	dir := t.TempDir()
	const src = `package sample
import "errors"
func MakeErr(flag bool, incoming error) error {
	if flag {
		return errors.New("boom")
	}
	return incoming
}
func CallErrorMethod() string {
	err := errors.New("boom")
	return err.Error()
}
`
	for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	prog, err := Func(pkg, pkg.Pkg.Scope().Lookup("MakeErr").(*types.Func), ModeFunction)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := ircheck.Validate(prog); err != nil {
		t.Fatal(err)
	}
	var foundOpenError bool
	for _, ty := range prog.Types {
		if iface, ok := ty.(ir.InterfaceType); ok && iface.MethodCount == 1 {
			if !iface.Open {
				t.Fatalf("expected inferred error interface to remain open when errors.New is used, got %+v", iface)
			}
			foundOpenError = true
		}
	}
	if !foundOpenError {
		t.Fatal("expected lowered error interface type")
	}

	callErr := pkg.Pkg.Scope().Lookup("CallErrorMethod").(*types.Func)
	if _, err := Func(pkg, callErr, ModeFunction); err == nil || !strings.Contains(err.Error(), "sample.go:11:") || !strings.Contains(err.Error(), "opaque errors do not model Error") {
		t.Fatalf("expected positioned opaque Error() rejection, got %v", err)
	}
}

func TestInterfaceCallEvaluationOrderInterference(t *testing.T) {
	dir := t.TempDir()
	const src = `package sample
import "io"

type closer struct{ pp **int }
func (c *closer) Close() error { *c.pp = nil; return nil }

type mutator interface{ Mutate() int }
type box struct{ pp **int; p *int }
func (b *box) Mutate() int { *b.pp = b.p; return 1 }

func ExternalInterfaceOrder(x int) int {
	p := &x
	pp := &p
	var c io.Closer = &closer{pp: pp}
	var err error
	**pp, err = 1, c.Close()
	_ = err
	return x
}

func LocalInterfaceAssignOrder(x int) int {
	p := &x
	pp := &p
	var m mutator = &box{pp: pp, p: p}
	var y int
	**pp, y = 1, m.Mutate()
	return x + y
}

func LocalInterfaceUpdateOrder(x int) int {
	p := &x
	var m mutator = &box{pp: &p, p: p}
	*p += m.Mutate()
	return x
}
`
	for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		fn, want string
	}{
		{"ExternalInterfaceOrder", "unsupported assignment evaluation order"},
		{"LocalInterfaceAssignOrder", "unsupported assignment evaluation order"},
		{"LocalInterfaceUpdateOrder", "unsupported compound assignment evaluation order"},
	} {
		fn := pkg.Pkg.Scope().Lookup(tc.fn).(*types.Func)
		if _, err := Func(pkg, fn, ModeFunction); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("%s: expected %q, got %v", tc.fn, tc.want, err)
		}
	}
}

func TestImplicitConstInheritsValue(t *testing.T) {
	dir := t.TempDir()
	const src = `package sample
const (
	A = iota + 1
	B
)
func Run() int { return B }`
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
	sel, err := callclosure.BuildFunc(pkg, root, false)
	if err != nil {
		t.Fatal(err)
	}
	a, b := sel.Node(pkg.Pkg.Scope().Lookup("A")), sel.Node(pkg.Pkg.Scope().Lookup("B"))
	if a == nil || b != a {
		t.Fatalf("B node = %v, want A's value %v", b, a)
	}
}

func TestOperandErrorOrder(t *testing.T) {
	dir := t.TempDir()
	const src = `package sample
func First(p *int) (int, int, int) { return global, *p, read(&global) }
func Second(p *int) (int, int, int) { return 0, *p, read(&global) }
func read(p *int) int { return *p }
var global int
`
	for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ fn, want string }{
		{"First", "non-local variable global is not supported yet"},
		{"Second", "unsupported evaluation order across calls"},
	} {
		fn := pkg.Pkg.Scope().Lookup(tc.fn).(*types.Func)
		if _, err := Func(pkg, fn, ModeFunction); err == nil || !strings.HasSuffix(err.Error(), tc.want) {
			t.Errorf("%s: got %v, want %q", tc.fn, err, tc.want)
		}
	}
}
