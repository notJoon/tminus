package ircheck

import (
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/tm"
)

func spanValid(sp ir.Span, numFiles int) bool {
	return numFiles >= 0 &&
		int(sp.File) >= 0 && int(sp.File) < numFiles &&
		sp.Start >= 0 && sp.End >= sp.Start
}

func validMethodOrder2(methodCount int, i0 int, i1 int) bool {
	if methodCount < 0 {
		return false
	}
	if i0 < 0 || i0 >= methodCount {
		return false
	}
	if i1 < 0 || i1 >= methodCount || i1 <= i0 {
		return false
	}
	return true
}

func validMethodOrder3(methodCount int, i0 int, i1 int, i2 int) bool {
	if !validMethodOrder2(methodCount, i0, i1) {
		return false
	}
	if i2 < 0 || i2 >= methodCount || i2 <= i1 {
		return false
	}
	return true
}

func blocksContain(blocks []int, target int) bool {
	for i := 0; i < len(blocks); i++ {
		if blocks[i] == target {
			return true
		}
	}
	return false
}

// recordIncomingJump models flowState.jump's (stmt.go:90-99) SSA value intersection
// and lexical-block stack LCA computation without requiring map[ir.LabelID]incoming.
func recordIncomingJump(f *flowState, edge *incoming, hasPending bool) {
	if !hasPending {
		d := make([]bool, len(f.defined))
		copy(d, f.defined)
		b := make([]int, len(f.blocks))
		copy(b, f.blocks)
		edge.defined = d
		edge.blocks = b
		return
	}
	for i := 0; i < len(edge.defined); i++ {
		edge.defined[i] = edge.defined[i] && f.defined[i]
	}
	for len(edge.blocks) > 0 && !blocksContain(f.blocks, edge.blocks[len(edge.blocks)-1]) {
		edge.blocks = edge.blocks[:len(edge.blocks)-1]
	}
}

// resolveIncomingLabel models flowState.label's (stmt.go:110-115) lexical block entry
// check and path-intersected SSA value availability merge.
func resolveIncomingLabel(f *flowState, edge *incoming) bool {
	if len(f.blocks) == 0 || !blocksContain(edge.blocks, f.blocks[len(f.blocks)-1]) {
		return false
	}
	for i := 0; i < len(f.defined); i++ {
		f.defined[i] = f.defined[i] && edge.defined[i]
	}
	return true
}

// VerifyFlowStateRestorePreservesSeen proves that flowState.restore rolls back
// path-local value availability (defined) without rolling back function-wide
// SSA single-definition tracking (seen) or block numbering (nextBlock).
func VerifyFlowStateRestorePreservesSeen(b0 bool, b1 bool, b2 bool, nb int, nl int) {
	f := flowState{
		seen:      []bool{false, false, false},
		defined:   []bool{false, false, false},
		nextBlock: nb,
		numLabels: nl,
	}
	f.seen[1] = true
	f.defined[1] = true

	saved := []bool{b0, b1, b2}
	f.restore(saved)

	tm.Assert(f.defined[0] == b0 && f.defined[1] == b1 && f.defined[2] == b2)
	tm.Assert(f.seen[1] && !f.seen[0] && !f.seen[2])
	tm.Assert(f.nextBlock == nb && f.numLabels == nl)
}

// VerifyFlowStateRestoreSliceAliasingCounterexample proves (via SAT witness + native playback)
// why checkStmt's ir.If handler (stmt.go:289) MUST clone `before` prior to restoring for Else:
// flowState.restore aliases its slice argument, so mutating f.defined in one branch after
// restore(before) silently mutates `before` itself.
func VerifyFlowStateRestoreSliceAliasingCounterexample(elseVal int) {
	tm.Expect("sat")
	tm.Assume(elseVal >= 0 && elseVal < 3)
	before := []bool{false, false, false}
	f := flowState{
		seen:    []bool{false, false, false},
		defined: []bool{false, false, false},
	}
	f.seen[0] = true
	f.defined[0] = true

	// Omitting clone prior to Else-branch restore:
	f.restore(before)

	f.seen[elseVal] = true
	f.defined[elseVal] = true

	f.restore(before)
	tm.Assert(!f.defined[elseVal])
}

// VerifyFlowStateRestoreClonedBranchIsolation proves that copying `before` into a fresh
// slice prior to restoring for Else preserves post-If isolation of `f.defined` while
// recording both branches' definitions in `f.seen`.
func VerifyFlowStateRestoreClonedBranchIsolation(thenVal int, elseVal int) {
	tm.Assume(thenVal >= 0 && thenVal < 3 && elseVal >= 0 && elseVal < 3)
	before := []bool{false, false, false}
	f := flowState{
		seen:    []bool{false, false, false},
		defined: []bool{false, false, false},
	}
	f.seen[thenVal] = true
	f.defined[thenVal] = true

	cloned := make([]bool, 3)
	copy(cloned, before)
	f.restore(cloned)

	f.seen[elseVal] = true
	f.defined[elseVal] = true

	f.restore(before)
	tm.Assert(!f.defined[0] && !f.defined[1] && !f.defined[2])
	tm.Assert(f.seen[thenVal] && f.seen[elseVal])
}

// VerifySpanSubslicePreservesValidity proves that shrinking a valid ir.Span with
// overflow-safe trim bounds always produces a valid ir.Span under checkSpan's rules.
func VerifySpanSubslicePreservesValidity(file ir.FileID, start int, end int, numFiles int, trimLeft int, trimRight int) {
	tm.Assume(numFiles > 0)
	tm.Assume(int(file) >= 0 && int(file) < numFiles)
	tm.Assume(start >= 0 && end >= start)
	tm.Assume(trimLeft >= 0 && trimLeft <= end-start)
	tm.Assume(trimRight >= 0 && trimRight <= (end-start)-trimLeft)

	parent := ir.Span{File: file, Start: start, End: end, Line: 1, Col: 1}
	child := ir.Span{File: parent.File, Start: parent.Start + trimLeft, End: parent.End - trimRight, Line: 1, Col: 1}

	tm.Assert(spanValid(parent, numFiles))
	tm.Assert(spanValid(child, numFiles))
	tm.Assert(child.End-child.Start <= parent.End-parent.Start)
}

// VerifySpanSubsliceOverflowCounterexample checks with Expect("sat") + playback that naive
// `trimLeft + trimRight <= end - start` overflows 64-bit signed int and breaks Span validity.
func VerifySpanSubsliceOverflowCounterexample(file ir.FileID, start int, end int, numFiles int, trimLeft int, trimRight int) {
	tm.Expect("sat")
	tm.Assume(numFiles > 0 && numFiles <= 1000)
	tm.Assume(int(file) >= 0 && int(file) < numFiles)
	tm.Assume(start >= 0 && end >= start && end <= 1000000)
	tm.Assume(trimLeft >= 0 && trimRight >= 0 && trimLeft+trimRight <= end-start)

	child := ir.Span{File: file, Start: start + trimLeft, End: end - trimRight, Line: 1, Col: 1}
	tm.Assert(spanValid(child, numFiles))
}

// VerifyMethodIndexStrictOrderImpliesBounds proves ircheck/check.go:92's method-table
// ordering rule implies distinctness and bounds for a 3-method projected interface table.
func VerifyMethodIndexStrictOrderImpliesBounds(methodCount int, i0 int, i1 int, i2 int) {
	tm.Assume(validMethodOrder3(methodCount, i0, i1, i2))

	tm.Assert(methodCount >= 3)
	tm.Assert(i0 >= 0 && i0 < i1 && i1 < i2 && i2 < methodCount)
	tm.Assert(i0 != i2)
}

// VerifyMethodIndexGapCounterexample checks with Expect("sat") + playback that a valid
// projected InterfaceType method list need NOT have contiguous indices.
func VerifyMethodIndexGapCounterexample(methodCount int, i0 int, i1 int) {
	tm.Expect("sat")
	tm.Assume(methodCount > 0 && methodCount <= 8)
	tm.Assume(validMethodOrder2(methodCount, i0, i1))

	tm.Assert(i1 == i0+1)
}

// VerifyFlowStateForwardJumpBlockLCA proves that under monotonic nextBlock++ allocation,
// forward jumps from two sibling inner blocks [1,2] and [1,3]:
// 1. Are rejected if the target label lies inside a sibling inner block [1,4], and
// 2. Succeed if the target label lies in the enclosing outer block [1], intersecting SSA availability.
func VerifyFlowStateForwardJumpBlockLCA(defOnAll bool, defOnlyFirst bool) {
	f := flowState{
		defined:   []bool{defOnAll, false},
		blocks:    []int{1},
		nextBlock: 1,
	}
	var edge incoming

	// Enter Then-block 1 -> blocks = [1, 2], define value 1 only here, jump to L:
	f.nextBlock++
	f.blocks = []int{1, f.nextBlock}
	f.defined = []bool{defOnAll, defOnlyFirst}
	recordIncomingJump(&f, &edge, false)
	f.blocks = f.blocks[:1]

	// Enter Else-block 2 -> blocks = [1, 3], value 1 not defined here, jump to L:
	f.nextBlock++
	f.blocks = []int{1, f.nextBlock}
	f.defined = []bool{defOnAll, false}
	recordIncomingJump(&f, &edge, true)
	f.blocks = f.blocks[:1]

	// Attempting to place Label L inside a third nested block [1, 4] must fail:
	f.nextBlock++
	f.blocks = []int{1, f.nextBlock}
	okInNested := resolveIncomingLabel(&f, &edge)
	f.blocks = f.blocks[:1]

	// Placing Label L in enclosing block [1] must succeed and intersect defined:
	f.defined = []bool{defOnAll, true}
	okInOuter := resolveIncomingLabel(&f, &edge)

	tm.Assert(!okInNested)
	tm.Assert(okInOuter)
	tm.Assert(f.defined[0] == defOnAll && !f.defined[1])
}

// VerifyFlowStateNonMonotonicBlockIDCounterexample proves (via SAT + playback) that
// monotonic nextBlock++ (never decrementing on block exit) is load-bearing in stmt.go:55:
// if block IDs were reused on pop, a jump out of one inner block would falsely pass
// resolveIncomingLabel inside a distinct sibling inner block.
func VerifyFlowStateNonMonotonicBlockIDCounterexample(depth int) {
	tm.Expect("sat")
	tm.Assume(depth == 1)
	f := flowState{
		defined:   []bool{true},
		blocks:    []int{depth},
		nextBlock: depth,
	}
	var edge incoming

	// Enter first inner block:
	f.nextBlock++
	f.blocks = []int{depth, f.nextBlock}
	recordIncomingJump(&f, &edge, false)
	// Buggy exit that decrements nextBlock along with popping blocks:
	f.blocks = f.blocks[:1]
	f.nextBlock--

	// Enter distinct sibling inner block (reusing ID depth+1) and place Label L inside it:
	f.nextBlock++
	f.blocks = []int{depth, f.nextBlock}
	allowedIntoSibling := resolveIncomingLabel(&f, &edge)

	tm.Assert(!allowedIntoSibling)
}

func VerifyImportedExpect(s string) {
	tm.Assert(ir.ValidExpect(s) == (s == "sat" || s == "unsat" || s == "error" || s == "vacuous"))
}

func VerifyGenericRange(id ir.TypeID, index int, n int) {
	tm.Assert(inRange(id, n) == (id >= 0 && int(id) < n))
	tm.Assert(inRange[int](index, n) == (index >= 0 && index < n))
}

func VerifyImportedBitsSignature(name string) {
	addSig, addOK := ir.BitsSignature("bits.Add64")
	tm.Assert(addOK && addSig.Width == 64 && addSig.Args == 3 && addSig.Results == 2 && !addSig.SignedResult)
	sig, ok := ir.BitsSignature(name)
	tm.Assert(!ok || (sig.Width == 8 || sig.Width == 16 || sig.Width == 32 || sig.Width == 64))
}

// VerifyFlowDefineSingleAssignment proves flowState.define accepts each in-range
// ValueID exactly once and that checkDefined then accepts only that ID.
func VerifyFlowDefineSingleAssignment(v ir.ValueID, w ir.ValueID) {
	f := flowState{seen: make([]bool, 3), defined: make([]bool, 3)}
	first := f.define(v)
	tm.Assert((first == nil) == inRange(v, 3))
	tm.Assert((f.checkDefined(w) == nil) == (first == nil && w == v))
	tm.Assert(f.define(v) != nil)
}

// VerifyFlowDefineAfterRestoreStillRejected proves restoring path-local
// availability does not reopen a ValueID for definition: SSA uniqueness is
// function-wide even when the value is unavailable on the current path.
func VerifyFlowDefineAfterRestoreStillRejected(v ir.ValueID) {
	tm.Assume(v >= 0 && v < 3)
	f := flowState{seen: make([]bool, 3), defined: make([]bool, 3)}
	before := make([]bool, 3)
	tm.Assert(f.define(v) == nil)
	f.restore(before)
	tm.Assert(f.checkDefined(v) != nil)
	tm.Assert(f.define(v) != nil)
}

// VerifyEvalArityTable proves every accepted Eval op takes at most three operands,
// that slice is the only three-operand op and panicked the only nullary one, and
// that type tests and map_has are not routed through the arity table.
func VerifyEvalArityTable(op ir.Op) {
	n, ok := evalArity[op]
	tm.Assert(!ok || n >= 0 && n <= 3)
	tm.Assert(!ok || (n == 3) == (op == ir.OpSlice))
	tm.Assert(!ok || (n == 0) == (op == ir.OpPanicked))
	_, typeIs := evalArity[ir.OpTypeIs]
	_, typeAssert := evalArity[ir.OpTypeAssert]
	_, mapHas := evalArity[ir.OpMapHas]
	tm.Assert(!typeIs && !typeAssert && !mapHas)
}
