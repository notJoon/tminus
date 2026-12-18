package frontend

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

func TestDiscoverProofs(t *testing.T) {
	root := t.TempDir()
	for path, src := range map[string]string{
		"cache/CACHEDIR.TAG": "Signature: 8a477f597d28d172789f06886806bc55\n# cache", "cache/skip.spec.json": "{}",
		"empty/CACHEDIR.TAG": "", "empty/keep.spec.json": "{}",
		"target/.rustc_info.json": "{}", "target/skip.spec.json": "{}",
		"go.mod": "module example\ngo 1.27.0\n", "a/a.go": "package a", "a/active_tminus_test.go": "package a",
		"a/other_tminus_test.go": "package a", "b/b.go": "package b",
		"b/off_tminus_test.go":      "//go:build ignored_tag\n\npackage b",
		"only/only_tminus_test.go":  "package only",
		"broken/bad_tminus_test.go": "invalid package",
		"off/off_tminus_test.go":    "//go:build ignored_tag\n\npackage off",
		"specs/only.spec.json":      "{}", "testdata/skip.spec.json": "{}", "nested/go.mod": "module nested", "nested/skip.spec.json": "{}",
	} {
		full := filepath.Join(root, path)
		if err := os.MkdirAll(filepath.Dir(full), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := DiscoverProofs(filepath.Join(root, "..."))
	want := []string{filepath.Join(root, "a"), filepath.Join(root, "broken"), filepath.Join(root, "empty", "keep.spec.json"), filepath.Join(root, "only"), filepath.Join(root, "specs", "only.spec.json")}
	if err != nil || !slices.Equal(got, want) {
		t.Fatalf("discovery: %v, %v", got, err)
	}
	got, err = DiscoverProofs(root)
	if err != nil || len(got) != 0 {
		t.Fatalf("single directory: %v, %v", got, err)
	}
}
