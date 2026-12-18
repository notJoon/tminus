package call_closure

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"regexp"
	"strings"

	"github.com/notJoon/tminus/internal/eval_order"
	"github.com/notJoon/tminus/internal/frontend"
)

var errorType = types.Universe.Lookup("error").Type()

// OpaqueErrors owns the lowering policy for stdlib errors.New and fmt.Errorf.
//
// Contract:
//   - Constructed errors model nilness only via a synthetic concrete payload tag
//     that is never registered as a user candidate in WorldCache, so inferred
//     error interfaces remain open rather than closing to synthetic implementors.
//   - Calling Error() on an interface that may hold an opaque error, or asserting
//     an Unwrap() interface when fmt.Errorf may wrap (%w), is rejected explicitly
//     with a source position.
type OpaqueErrors struct {
	typ     *types.Named
	mayWrap bool
}

// Type returns the synthetic concrete payload type for opaque errors, or nil if none were observed.
func (e OpaqueErrors) Type() *types.Named { return e.typ }

// ErrorConstructor reports whether f is stdlib errors.New or fmt.Errorf.
func ErrorConstructor(f *types.Func) bool {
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

func (e *OpaqueErrors) observeCall(info *types.Info, call *ast.CallExpr, f *types.Func) {
	if !ErrorConstructor(f) {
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

// Implements reports whether the synthetic opaque error implements iface.
func (e OpaqueErrors) Implements(iface *types.Interface) bool {
	return e.typ != nil && iface != nil && types.Implements(e.typ, iface)
}

// RejectsUnwrap reports whether asserting target from source must be rejected due to opaque %w wrapping.
func (e OpaqueErrors) RejectsUnwrap(target types.Type, source *types.Interface) bool {
	return e.mayWrap && observesUnwrap(target) && e.Implements(source)
}

// CanFormatErrorArg reports whether arg can be formatted by fmt.Errorf without invoking user methods.
func CanFormatErrorArg(info *types.Info, worlds *WorldCache, arg ast.Expr) bool {
	ty := info.TypeOf(arg)
	if safeFormatArg(ty) || info.Types[arg].IsNil() {
		return true
	}
	if types.Identical(ty, errorType) {
		world, configured := worlds.Lookup(ty)
		return !configured && len(world) == 0
	}
	return false
}

// safeFormatArg rejects aggregates or types with String/Error/Format/GoString methods.
func safeFormatArg(t types.Type) bool {
	for _, name := range []string{"String", "Error", "Format", "GoString"} {
		if method, _, _ := types.LookupFieldOrMethod(t, false, nil, name); method != nil {
			return false
		}
	}
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	_, scalar := t.Underlying().(*types.Basic)
	return scalar
}

// isPanicFormatCall reports whether f is a modeled formatting helper inside panic(...).
func isPanicFormatCall(f *types.Func) bool {
	if f == nil || f.Pkg() == nil {
		return false
	}
	switch f.Pkg().Path() {
	case "fmt":
		switch f.Name() {
		case "Sprintf", "Sprint", "Errorf":
			return true
		}
	case "errors":
		return f.Name() == "New"
	case "strconv":
		switch f.Name() {
		case "Itoa", "FormatInt", "FormatUint", "FormatBool":
			return true
		}
	}
	return false
}

// PanicOperands collects the sub-expressions evaluated by a panic payload in evaluation order.
// Selection and lowering must visit the same operands in the same order.
func PanicOperands(pkg *frontend.TypedPackage, expr ast.Expr) ([]ast.Expr, error) {
	info := pkg.Info
	var operands []ast.Expr
	var collect func(ast.Expr) error
	collect = func(expr ast.Expr) error {
		expr = ast.Unparen(expr)
		switch e := expr.(type) {
		case *ast.BinaryExpr:
			if e.Op == token.ADD && IsString(info.TypeOf(e)) {
				if err := collect(e.X); err != nil {
					return err
				}
				return collect(e.Y)
			}
		case *ast.CallExpr:
			if info.Types[e.Fun].IsType() && len(e.Args) == 1 && IsString(info.TypeOf(e)) {
				return collect(e.Args[0])
			}
			f, _ := eval_order.CalleeFunc(info, e.Fun)
			if isPanicFormatCall(f) {
				for _, arg := range e.Args {
					if f.Pkg().Path() == "fmt" && !safeFormatArg(info.TypeOf(arg)) {
						return fmt.Errorf("%s: unsupported panic formatting of %s: may invoke user methods", pkg.Fset.PositionFor(arg.Pos(), false), info.TypeOf(arg))
					}
					if err := collect(arg); err != nil {
						return err
					}
				}
				return nil
			}
		}
		operands = append(operands, expr)
		return nil
	}
	if err := collect(expr); err != nil {
		return nil, err
	}
	return operands, nil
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

var (
	// Match only directives with an unambiguous verb boundary. A malformed
	// directive can consume a different number of bytes before the next percent.
	formatDirective = regexp.MustCompile(`^([-+# 0-9.*]|\[[0-9]+\])*[a-zA-Z]`)
	// Only consume a percent after ordered flags, width and precision. In
	// "%*+%w" the '+' is already a verb, so the next percent starts a new verb.
	percentDirective = regexp.MustCompile(`^[-+# 0]*([0-9]+|\*)?(\.([0-9]+|\*)?)?%`)
)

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
