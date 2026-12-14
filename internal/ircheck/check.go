// Package ircheck validates an ir.Program and emits CheckedProgram,
// the JSON serialization boundary consumed by the Rust stages.
package ircheck

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"

	"github.com/notJoon/tminus/internal/ir"
)

// CheckedProgram is a Program that passed ID range, operand type, call
// signature and def-before-use checks. It is read-only.
type CheckedProgram struct {
	prog ir.Program
}

// Check validates ID ranges, def-before-use, types, calls, and assertions.
// The CheckedProgram shares slice storage with draft, so callers must not
// mutate draft afterwards.
func Check(draft *ir.Program) (*CheckedProgram, error) {
	if draft == nil {
		return nil, errors.New("nil Program")
	}

	prog := *draft
	// Hand-built programs may leave Version unset.
	if prog.Version == 0 {
		prog.Version = ir.Version
	} else if prog.Version != ir.Version {
		return nil, fmt.Errorf("unsupported IR version %d: regenerate the program with tminus-lower", prog.Version)
	}
	if err := checkProgram(&prog); err != nil {
		return nil, err
	}
	return &CheckedProgram{prog: prog}, nil
}

// MarshalJSON encodes the validated IR program.
func (c *CheckedProgram) MarshalJSON() ([]byte, error) {
	return json.Marshal(c.prog)
}

// WriteJSON writes indented CheckedProgram JSON followed by a newline.
func (c *CheckedProgram) WriteJSON(w io.Writer) error {
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	return enc.Encode(c.prog)
}

func checkProgram(p *ir.Program) error {
	for i, ty := range p.Types {
		if ty == nil {
			return fmt.Errorf("types[%d]: nil type", i)
		}
		switch t := ty.(type) {
		case ir.IntType:
			if t.Bits <= 0 {
				return fmt.Errorf("types[%d]: invalid int bit width %d", i, t.Bits)
			}
		case ir.ArrayType:
			if t.Len < 0 || !validTypeID(p, t.Elem) {
				return fmt.Errorf("types[%d]: invalid array", i)
			}
		case ir.SliceType:
			if !validTypeID(p, t.Elem) {
				return fmt.Errorf("types[%d]: invalid slice", i)
			}
		case ir.PointerType:
			if !validTypeID(p, t.Elem) {
				return fmt.Errorf("types[%d]: invalid pointer", i)
			}
		case ir.InterfaceType:
			if t.MethodCount < 0 {
				return fmt.Errorf("types[%d]: negative interface method count", i)
			}
			for j, id := range t.Implementors {
				if !validTypeID(p, id) {
					return fmt.Errorf("types[%d].implementors[%d]: invalid type %d", i, j, id)
				}
				base := id
				if named, ok := p.Types[id].(ir.NamedType); ok {
					base = named.Underlying
				}
				if !validTypeID(p, base) || isType[ir.NamedType](p, base) || isType[ir.InterfaceType](p, base) {
					return fmt.Errorf("types[%d].implementors[%d]: type %d must be concrete", i, j, id)
				}
			}
			for j, method := range t.Methods {
				if method.Index < 0 || method.Index >= t.MethodCount || j > 0 && method.Index <= t.Methods[j-1].Index {
					return fmt.Errorf("types[%d].methods[%d]: invalid method index %d", i, j, method.Index)
				}
				for _, ids := range [][]ir.TypeID{method.Params, method.Results} {
					for _, id := range ids {
						if !validTypeID(p, id) {
							return fmt.Errorf("types[%d]: invalid interface method signature", i)
						}
					}
				}
			}
		case ir.NamedType:
			if !validTypeID(p, t.Underlying) || isType[ir.NamedType](p, t.Underlying) {
				return fmt.Errorf("types[%d]: invalid underlying type", i)
			}
			for _, m := range t.Methods {
				if !validFuncID(p, m) || p.Funcs[m].Recv == nil || p.Funcs[m].Recv.Type != ir.TypeID(i) {
					return fmt.Errorf("types[%d]: invalid method %d", i, m)
				}
			}
		}
	}

	if !validFuncID(p, p.GlobalInit) {
		return fmt.Errorf("global_init FuncID %d out of range", p.GlobalInit)
	}
	for i, fid := range p.InitFuncs {
		if !validFuncID(p, fid) {
			return fmt.Errorf("init_funcs[%d]: FuncID %d out of range", i, fid)
		}
	}
	for i, g := range p.Globals {
		if !validTypeID(p, g.Type) {
			return fmt.Errorf("globals[%d]: TypeID %d out of range", i, g.Type)
		}
		if err := checkSpan(p, &g.Span); err != nil {
			return fmt.Errorf("globals[%d]: %w", i, err)
		}
	}

	// Signatures first, so Call checks can trust any callee's Params and Locals.
	for i := range p.Funcs {
		if err := checkSignature(p, ir.FuncID(i), &p.Funcs[i]); err != nil {
			return err
		}
	}

	harnesses := make([]bool, len(p.Funcs))
	for i, h := range p.Specs {
		for id := range h.Contracts {
			if !inRange(id, len(p.ContractTargets)) {
				return fmt.Errorf("specs[%d].contracts[%d]: invalid contract target", i, id)
			}
		}
		if !validFuncID(p, h.Harness) {
			return fmt.Errorf("specs[%d] (%s): harness FuncID %d out of range", i, h.ID, h.Harness)
		}
		harnesses[h.Harness] = true
		if !ir.ValidExpect(h.Expect) {
			return fmt.Errorf("specs[%d] (%s): invalid expect %q", i, h.ID, h.Expect)
		}
		for fid := range h.FuncLoopFuel {
			if !validFuncID(p, fid) {
				return fmt.Errorf("specs[%d] (%s): func_loop_fuel FuncID %d out of range", i, h.ID, fid)
			}
		}
	}
	for i := range p.Funcs {
		if err := checkBody(p, &p.Funcs[i], harnesses[i]); err != nil {
			return err
		}
	}
	return nil
}

func checkSignature(p *ir.Program, fid ir.FuncID, fn *ir.Func) error {
	if id := fn.Contract; id != nil && (!inRange(*id, len(p.ContractTargets)) || p.ContractTargets[*id] != fn.Name) {
		return fmt.Errorf("funcs[%d]: invalid contract target %d", fid, *id)
	}
	if err := checkSpan(p, fn.Span); err != nil {
		return fmt.Errorf("func %d (%s): %w", fid, fn.Name, err)
	}
	for i, loc := range fn.Locals {
		if !validTypeID(p, loc.Type) {
			return fmt.Errorf("func %s locals[%d]: TypeID %d out of range", fn.Name, i, loc.Type)
		}
		if err := checkSpan(p, loc.Span); err != nil {
			return fmt.Errorf("func %s locals[%d]: %w", fn.Name, i, err)
		}
	}

	seenParam := make([]bool, len(fn.Locals))
	for i, pid := range fn.Params {
		if !inRange(pid, len(fn.Locals)) {
			return fmt.Errorf("func %s params[%d]: LocalID %d out of range", fn.Name, i, pid)
		}
		if seenParam[pid] {
			return fmt.Errorf("func %s params[%d]: duplicate LocalID %d", fn.Name, i, pid)
		}
		seenParam[pid] = true
	}

	if r := fn.Recv; r != nil {
		if !isType[ir.NamedType](p, r.Type) || len(fn.Params) == 0 {
			return fmt.Errorf("func %s: invalid receiver", fn.Name)
		}
		ty := fn.Locals[fn.Params[0]].Type
		if r.Ptr {
			ptr, ok := p.Types[ty].(ir.PointerType)
			if !ok {
				return fmt.Errorf("func %s: expected pointer receiver", fn.Name)
			}
			ty = ptr.Elem
		}
		if ty != r.Type {
			return fmt.Errorf("func %s: receiver type mismatch", fn.Name)
		}
	}
	for i, rty := range fn.Results {
		if !validTypeID(p, rty) {
			return fmt.Errorf("func %s results[%d]: TypeID %d out of range", fn.Name, i, rty)
		}
	}
	for i, vty := range fn.Values {
		if !validTypeID(p, vty) {
			return fmt.Errorf("func %s values[%d]: TypeID %d out of range", fn.Name, i, vty)
		}
	}
	return nil
}

func checkSpan(p *ir.Program, sp *ir.Span) error {
	if sp == nil {
		return nil
	}
	if !inRange(sp.File, len(p.Files)) {
		return fmt.Errorf("Span FileID %d out of range", sp.File)
	}
	if sp.Start < 0 || sp.End < sp.Start {
		return fmt.Errorf("invalid Span offsets [%d, %d]", sp.Start, sp.End)
	}
	return nil
}
