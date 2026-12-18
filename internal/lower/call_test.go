package lower

import (
	"errors"
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
)

func TestModeledBodyError(t *testing.T) {
	for _, tc := range []struct {
		name, src, want string
		unsupported     bool
	}{
		{"external", "import \"strconv\"\nfunc VerifyCase(x int) { _ = strconv.Itoa(x) }", "sample.go:3:30: Go harness requires a modeled body for strconv.Itoa", true},
		{"type", "func VerifyCase() { var x int = false; _ = x }", "cannot use false", false},
		{"harness", "func VerifyCase() int { return 1 }", "harness must not return values", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, body := range map[string]string{"go.mod": "module sample\n", "sample.go": "package sample\n" + tc.src} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
					t.Fatal(err)
				}
			}
			pkg, err := frontend.Load(dir, nil)
			if err == nil {
				_, err = Func(pkg, pkg.Pkg.Scope().Lookup("VerifyCase").(*types.Func), ModeGoProof)
			}
			var unsupported *unsupportedError
			if err == nil || !strings.Contains(err.Error(), tc.want) || errors.As(fmt.Errorf("lower: %w", err), &unsupported) != tc.unsupported {
				t.Fatalf("unexpected error: %v", err)
			}
		})
	}
}
