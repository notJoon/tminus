// Package ircheck validates an ir.Program and emits CheckedProgram,
// the JSON serialization boundary consumed by the Rust stages.
package ircheck

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

// CheckedProgram is a Program that passed ID range, operand type, call
// signature, control-flow exit, zero-size pointer, and def-before-use checks.
//
// Boundary contract: any Program accepted by Check satisfies vcgen::validate
// and never fails VC generation with VcError::InvalidIr. CheckedProgram is
// read-only and shares slice storage with draft.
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

// Program returns a shallow copy of the validated IR program for read-only inspection.
// The returned value shares slice and map storage with the CheckedProgram; callers must not mutate them.
func (c *CheckedProgram) Program() ir.Program {
	return c.prog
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
			if expected, known := knownZeroSize(p, t.Elem); known && t.ZeroSize != expected {
				return fmt.Errorf("types[%d].zero_size: expected %t for pointee type %d", i, expected, t.Elem)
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
		if !h.Expect.Valid() {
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
	for i := range p.Specs {
		if err := checkSpecContracts(p, i, &p.Specs[i]); err != nil {
			return err
		}
	}
	return nil
}

// knownZeroSize mirrors vcgen::validate::known_zero_size: a retained nonzero
// field proves storage, while an empty struct projection or external type leaves
// zero-size status unknown at the IR level.
func knownZeroSize(p *ir.Program, id ir.TypeID) (zero bool, known bool) {
	pending := []ir.TypeID{id}
	seen := map[ir.TypeID]bool{}
	definiteZero := true
	for len(pending) > 0 {
		curr := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if seen[curr] {
			definiteZero = false
			continue
		}
		seen[curr] = true
		u := p.Underlying(curr)
		if !validTypeID(p, u) {
			return false, false
		}
		switch t := p.Types[u].(type) {
		case ir.ArrayType:
			if t.Len > 0 {
				pending = append(pending, t.Elem)
			}
		case ir.StructType:
			definiteZero = false
			for _, f := range t.Fields {
				pending = append(pending, f.Type)
			}
		case ir.ExternalType:
			definiteZero = false
		default:
			return false, true
		}
	}
	if definiteZero {
		return true, true
	}
	return false, false
}

func checkSpecContracts(p *ir.Program, specIdx int, spec *ir.Spec) error {
	if len(spec.Contracts) == 0 {
		return nil
	}
	visited := map[ir.FuncID]bool{spec.Harness: true}
	queue := []ir.FuncID{spec.Harness}
	isZeroSizePtr := func(ty ir.TypeID) bool {
		ptr, ok := p.Types[p.Underlying(ty)].(ir.PointerType)
		return ok && ptr.ZeroSize
	}
	operandType := func(fn *ir.Func, op ir.Operand) ir.TypeID {
		switch v := op.(type) {
		case ir.Value:
			return fn.Values[v.ID]
		case ir.Const:
			return v.Type
		default:
			return -1
		}
	}
	var checkBlock func(fn *ir.Func, body ir.Block) error
	checkBlock = func(fn *ir.Func, body ir.Block) error {
		for _, stmt := range body {
			switch s := stmt.(type) {
			case ir.Unwind:
				if err := checkBlock(fn, s.Body); err != nil {
					return err
				}
			case ir.If:
				if err := checkBlock(fn, s.Then); err != nil {
					return err
				}
				if err := checkBlock(fn, s.Else); err != nil {
					return err
				}
			case ir.Loop:
				for _, sub := range []ir.Block{s.Head, s.Body, s.Post} {
					if err := checkBlock(fn, sub); err != nil {
						return err
					}
				}
			case ir.Call:
				var cid *ir.ContractID
				switch s.Callee.Kind {
				case ir.CalleeFunc:
					cid = p.Funcs[s.Callee.Func].Contract
					if cid == nil && !slices.Contains(spec.Opaque, p.Funcs[s.Callee.Func].Name) && !slices.Contains(spec.OpaqueFunction, p.Funcs[s.Callee.Func].Name) && !visited[s.Callee.Func] {
						visited[s.Callee.Func] = true
						queue = append(queue, s.Callee.Func)
					}
				case ir.CalleeIface:
					cid = s.Callee.Contract
					if s.Callee.Func != 0 && !visited[s.Callee.Func] {
						visited[s.Callee.Func] = true
						queue = append(queue, s.Callee.Func)
					}
				default:
					cid = s.Callee.Contract
				}
				if cid == nil {
					continue
				}
				preds := spec.Contracts[*cid]
				if len(preds) == 0 {
					continue
				}
				referenced := func(sym string) bool {
					return slices.ContainsFunc(preds, func(pr ir.Predicate) bool {
						return slices.Contains(pr.Symbols, sym)
					})
				}
				for i, arg := range s.Args {
					if _, isNil := arg.(ir.Const); !isNil && isZeroSizePtr(operandType(fn, arg)) {
						if sym := fmt.Sprintf("arg%d", i); referenced(sym) {
							return fmt.Errorf("specs[%d] (%s) contract %s: binding %s cannot observe pointers to zero-size type", specIdx, spec.ID, p.ContractTargets[*cid], sym)
						}
					}
				}
				for i, dst := range s.Dsts {
					if isZeroSizePtr(fn.Values[dst]) {
						if sym := fmt.Sprintf("result%d", i); referenced(sym) {
							return fmt.Errorf("specs[%d] (%s) contract %s: binding %s cannot observe pointers to zero-size type", specIdx, spec.ID, p.ContractTargets[*cid], sym)
						}
					}
				}
			}
		}
		return nil
	}
	for len(queue) > 0 {
		fid := queue[0]
		queue = queue[1:]
		if err := checkBlock(&p.Funcs[fid], p.Funcs[fid].Body); err != nil {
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
