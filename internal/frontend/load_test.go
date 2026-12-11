package frontend_test

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
)

func TestLoadSuiteSpecAndPackage(t *testing.T) {
	specPath := filepath.Join("..", "..", "testdata", "exchange", "exchange.spec.json")
	suite, err := frontend.LoadSuiteSpec(specPath)
	if err != nil {
		t.Fatalf("LoadSuiteSpec failed: %v", err)
	}
	wantDir := filepath.Join("..", "..", "testdata", "exchange")
	if suite.PackageDir != wantDir {
		t.Fatalf("PackageDir = %q, want %q", suite.PackageDir, wantDir)
	}
	if len(suite.Specs) != 2 {
		t.Fatalf("len(Specs) = %d, want 2", len(suite.Specs))
	}

	pkg, err := frontend.Load(suite.PackageDir, suite.Files)
	if err != nil {
		t.Fatalf("Load failed: %v", err)
	}
	if len(pkg.Files) != 1 {
		t.Fatalf("len(Files) = %d, want 1", len(pkg.Files))
	}
	if len(pkg.Info.Defs) == 0 || len(pkg.Info.Uses) == 0 || len(pkg.Info.Types) == 0 {
		t.Fatalf("expected Defs, Uses, and Types to be populated")
	}
}

func TestLoadSuiteSpecRejectsUnknownFields(t *testing.T) {
	tmp := filepath.Join(t.TempDir(), "bad.spec.json")
	if err := os.WriteFile(tmp, []byte(`{"suite_name":"x","package_dir":".","unknown_key":1}`), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := frontend.LoadSuiteSpec(tmp); err == nil {
		t.Fatal("expected unknown field in spec JSON to be rejected")
	}
}
