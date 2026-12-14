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
			if _, err := os.Stat(filepath.Join(path, "go.mod")); err == nil {
				return filepath.SkipDir
			} else if !os.IsNotExist(err) {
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
		if strings.HasSuffix(name, "_tminus_test.go") && !checked[dir] {
			checked[dir] = true
			files, err := listPackageFiles(dir)
			if err != nil {
				return err
			}
			for _, name := range files.TestGoFiles {
				if strings.HasSuffix(name, "_tminus_test.go") {
					paths = append(paths, dir)
					break
				}
			}
		}
		return nil
	})
	return paths, err
}
