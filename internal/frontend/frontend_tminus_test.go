package frontend

import "github.com/notJoon/tminus/tm"

func packageFilesLowerable(f packageFiles) bool {
	return f.Error == nil && len(f.CgoFiles) == 0 && len(f.GoFiles) > 0
}

// Verifies packageFiles classification with []string slices and error pointer state.
func VerifyPackageFilesLowerable(goFile, testFile string) {
	tm.Assume(goFile != "")
	files := packageFiles{
		GoFiles:     []string{goFile},
		TestGoFiles: []string{testFile},
	}
	withCgo := packageFiles{
		GoFiles:  []string{goFile},
		CgoFiles: []string{"bridge.go"},
	}
	emptyProd := packageFiles{
		TestGoFiles: []string{testFile},
	}
	tm.Assert(packageFilesLowerable(files))
	tm.Assert(!packageFilesLowerable(withCgo))
	tm.Assert(!packageFilesLowerable(emptyProd))
}
