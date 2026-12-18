package frontend

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
)

// DiscoverProofs returns spec files and directories containing active Go harness
// files. A directory ending in /... also includes the packages below it.
func DiscoverProofs(pattern string) ([]string, error) {
	root := filepath.Clean(pattern)
	recursive := filepath.Base(root) == "..."
	if recursive {
		root = filepath.Dir(root)
	}
	root, err := filepath.Abs(root)
	if err != nil {
		return nil, err
	}
	paths := []string{}
	checked := map[string]bool{}
	err = filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		name := entry.Name()
		if entry.IsDir() {
			if path == root {
				return nil
			}
			if !recursive || name == "vendor" || name == "testdata" || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") {
				return filepath.SkipDir
			}
			_, err := os.Stat(filepath.Join(path, "go.mod"))
			if err == nil {
				return filepath.SkipDir
			}
			if !os.IsNotExist(err) {
				return err
			}
			return nil
		}
		if path == root {
			return fmt.Errorf("expected a package directory: %s", path)
		}
		if strings.HasSuffix(name, ".spec.json") {
			paths = append(paths, path)
			return nil
		}
		dir := filepath.Dir(path)
		if isHarnessFile(name) && !checked[dir] {
			checked[dir] = true
			if hasActiveHarness(dir) {
				paths = append(paths, dir)
			}
		}
		return nil
	})
	return paths, err
}

func hasActiveHarness(dir string) bool {
	files, err := listPackageFiles(dir)
	if err != nil {
		return true
	}
	for _, name := range files.TestGoFiles {
		if isHarnessFile(name) {
			return true
		}
	}
	return false
}
