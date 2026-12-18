package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"regexp"
	"strings"

	"github.com/notJoon/tminus/internal/ir"
)

// opaqueErrors owns the lowering policy for stdlib errors.New and fmt.Errorf.
//
// Contract:
//   - Constructed errors model nilness only via a synthetic concrete payload tag
//     that is never registered as a user candidate in worldCache, so inferred
//     error interfaces remain open rather than closing to synthetic implementors.
//   - Calling Error() on an interface that may hold an opaque error, or asserting
//     an Unwrap() interface when fmt.Errorf may wrap (%w), is rejected explicitly
//     with a source position.
type opaqueErrors struct {
	typ     *types.Named
	mayWrap bool
}

func errorConstructor(f *types.Func) bool {
	if f == nil || f.Pkg() == nil || f.Pkg().Scope().Lookup(f.Name()) != f {
		return false
	}
	return f.Pkg().Path() == "errors" && f.Name() == "New" || f.Pkg().Path() == "fmt" && f.Name() == "Errorf"
}

func newOpaqueErrorType() *types.Named {
	t := types.NewNamed(types.NewTypeName(token.NoPos, nil, "$opaqueError", nil), types.Typ[types.Bool], nil)
	recv := types.NewVar(token.NoPos, nil, "", t)
	result := types.NewVar(token.NoPos, nil, "", types.Typ[types.String])
	t.AddMethod(types.NewFunc(token.NoPos, nil, "Error", types.NewSignatureType(recv, nil, nil, nil, types.NewTuple(result), false)))
	return t
}

func (e *opaqueErrors) observeCall(info *types.Info, call *ast.CallExpr, f *types.Func) {
	if !errorConstructor(f) {
		return
	}
	if e.typ == nil {
		e.typ = newOpaqueErrorType()
	}
	if f.Name() == "Errorf" && len(call.Args) > 0 {
		format := info.Types[call.Args[0]].Value
		e.mayWrap = e.mayWrap || format == nil || mayWrapFormat(constant.StringVal(format))
	}
}

func (e opaqueErrors) implements(iface *types.Interface) bool {
	return e.typ != nil && iface != nil && types.Implements(e.typ, iface)
}

func (e opaqueErrors) rejectsUnwrap(target types.Type, source *types.Interface) bool {
	return e.mayWrap && observesUnwrap(target) && e.implements(source)
}

func (fb *funcBuilder) lowerError(c *ast.CallExpr, f *types.Func) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	if f.Pkg().Path() == "fmt" {
		if _, multi := info.TypeOf(c.Args[0]).(*types.Tuple); multi {
			return nil, fmt.Errorf("%s: unsupported multi-result formatting call", fb.l.pos(c))
		}
		for _, arg := range c.Args[1:] {
			if !canFormatErrorArg(info, &fb.l.types.worlds, arg) {
				return nil, fmt.Errorf("%s: unsupported formatting of %s: may invoke user methods", fb.l.pos(arg), info.TypeOf(arg))
			}
		}
	}
	if _, err := fb.exprList(c.Args); err != nil {
		return nil, err
	}
	payload, err := fb.l.types.lower(fb.l.sel.opaque.typ)
	if err != nil {
		return nil, err
	}
	v, err := fb.coerceAt(c, ir.Const{Type: payload, Bool: true}, info.TypeOf(c))
	return []ir.Operand{v}, err
}

func canFormatErrorArg(info *types.Info, worlds *worldCache, arg ast.Expr) bool {
	ty := info.TypeOf(arg)
	if safeFormatArg(ty) || info.Types[arg].IsNil() {
		return true
	}
	if types.Identical(ty, errorType) {
		world, configured := worlds.implementors(ty)
		return !configured && len(world) == 0
	}
	return false
}

// A fmt.Errorf wrapper exposes Error and one of two Unwrap signatures.
func observesUnwrap(t types.Type) bool {
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return false
	}
	unwrap := false
	for method := range iface.Methods() {
		sig := method.Type().(*types.Signature)
		if sig.Params().Len() != 0 || sig.Results().Len() != 1 {
			return false
		}
		result := sig.Results().At(0).Type()
		switch method.Name() {
		case "Error":
			if !types.Identical(result, types.Typ[types.String]) {
				return false
			}
		case "Unwrap":
			unwrap = types.Identical(result, errorType) || types.Identical(result, types.NewSlice(errorType))
		default:
			return false
		}
	}
	return unwrap
}

// Match only directives with an unambiguous verb boundary. A malformed
// directive can consume a different number of bytes before the next percent.
var formatDirective = regexp.MustCompile(`^([-+# 0-9.*]|\[[0-9]+\])*[a-zA-Z]`)

// Only consume a percent after ordered flags, width and precision. In
// "%*+%w" the '+' is already a verb, so the next percent starts a new verb.
var percentDirective = regexp.MustCompile(`^[-+# 0]*([0-9]+|\*)?(\.([0-9]+|\*)?)?%`)

func mayWrapFormat(format string) bool {
	for {
		_, tail, ok := strings.Cut(format, "%")
		if !ok {
			return false
		}
		if percent := percentDirective.FindString(tail); percent != "" {
			format = tail[len(percent):]
			continue
		}
		directive := formatDirective.FindString(tail)
		if directive == "" {
			return strings.Contains(tail, "w")
		}
		if strings.HasSuffix(directive, "w") {
			return true
		}
		format = tail[len(directive):]
	}
}
