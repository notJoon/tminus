// Package frontend parses and type-checks Go/Gno sources into a TypedPackage
// using go/parser and go/types.
package frontend

import (
	"go/ast"
	"go/token"
	"go/types"
)

// TypedPackage is the frontend output. AST nodes and types.Info keys are only
// valid inside this Go process and never cross the IR boundary.
type TypedPackage struct {
	Fset  *token.FileSet
	Files []*ast.File // in file order
	Pkg   *types.Package
	Info  *types.Info // Defs, Uses, Types and Selections drive lowering
}
