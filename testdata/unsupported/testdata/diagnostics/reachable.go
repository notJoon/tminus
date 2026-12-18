package diagnostics

import "go/types"

func path(f *types.Func) string {
	if f == nil {
		return ""
	}
	return f.Pkg().Path()
}
