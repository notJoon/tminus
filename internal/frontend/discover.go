package frontend

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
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
			if !recursive || name == "vendor" || name == "testdata" || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || isCacheDir(path, name) {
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
	return slices.ContainsFunc(files.TestGoFiles, isHarnessFile)
}

// isCacheDir reports whether dir is a build cache: a directory marked with
// CACHEDIR.TAG, or a Cargo target directory.
func isCacheDir(dir, name string) bool {
	const signature = "Signature: 8a477f597d28d172789f06886806bc55"
	if tag, err := os.Open(filepath.Join(dir, "CACHEDIR.TAG")); err == nil {
		defer tag.Close()
		var prefix [len(signature)]byte
		if _, err := io.ReadFull(tag, prefix[:]); err == nil && string(prefix[:]) == signature {
			return true
		}
	}
	if name != "target" {
		return false
	}
	_, err := os.Stat(filepath.Join(dir, ".rustc_info.json"))
	return err == nil
}
