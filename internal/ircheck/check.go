package ircheck

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/lower"
)

// Check validates ID ranges, def-before-use, types, calls, and assertions.
// The CheckedProgram shares storage with draft, so Check takes ownership of
// it and callers must not mutate draft afterwards.
func Check(draft *lower.CoreDraft) (*CheckedProgram, error) {
	if draft == nil {
		return nil, errors.New("nil CoreDraft")
	}

	prog := draft.Program
	// Hand-built drafts may leave Version unset.
	prog.Version = ir.Version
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
			for _, list := range []struct {
				name string
				ids  []ir.TypeID
			}{{"implementors", t.Implementors}, {"known_matches", t.KnownMatches}} {
				for j, id := range list.ids {
					if !validTypeID(p, id) {
						return fmt.Errorf("types[%d].%s[%d]: invalid type %d", i, list.name, j, id)
					}
					underlying := id
					if named, ok := p.Types[id].(ir.NamedType); ok {
						underlying = named.Underlying
					}
					if isType[ir.InterfaceType](p, underlying) {
						return fmt.Errorf("types[%d].%s[%d]: type %d must be concrete", i, list.name, j, id)
					}
				}
			}
			for _, method := range t.Methods {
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
		if !validFuncID(p, h.Harness) {
			return fmt.Errorf("specs[%d] (%s): harness FuncID %d out of range", i, h.ID, h.Harness)
		}
		harnesses[h.Harness] = true
		if h.Expect != "sat" && h.Expect != "unsat" {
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
	// Spec harness statements have no Go source position.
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
