package lower

import (
	"go/token"
	"go/types"
	"testing"
)

func TestScanReplayReservedNames(t *testing.T) {
	for _, name := range []string{"tminusArg0", "TminusPlaybackSetup", "true", "new", "make", "int", "any"} {
		t.Run(name, func(t *testing.T) {
			pkg := types.NewPackage("p", "p")
			pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, name, types.Typ[types.Int]))
			f := types.NewFunc(token.NoPos, pkg, "F", types.NewSignatureType(nil, nil, nil, nil, nil, false))
			if got := scanReplay(pkg, f).Skip; got != "package declares "+name+", which playback reserves" {
				t.Fatalf("unexpected skip %q", got)
			}
		})
	}
}

func TestScanReplayInaccessiblePaths(t *testing.T) {
	pkg := types.NewPackage("p", "p")
	other := types.NewPackage("q", "q")
	field := func(pkg *types.Package, name string, typ types.Type) *types.Var {
		return types.NewField(token.NoPos, pkg, name, typ, false)
	}
	inner := types.NewStruct([]*types.Var{field(other, "secret", types.Typ[types.Bool])}, nil)
	outer := types.NewStruct([]*types.Var{field(pkg, "Inner", types.NewArray(types.NewPointer(inner), 1)), field(pkg, "local", types.Typ[types.Bool])}, nil)
	p := types.NewVar(token.NoPos, pkg, "arg", outer)
	f := types.NewFunc(token.NoPos, pkg, "F", types.NewSignatureType(nil, nil, nil, types.NewTuple(p), nil, false))
	got := scanReplay(pkg, f).Params[0].Inaccessible
	if len(got) != 1 || got[0] != ".Inner[]*.secret" {
		t.Fatal(got)
	}
}
