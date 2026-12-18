package frontend

import "github.com/notJoon/tminus/tm"

func validSpanBounds(start, end, rawLen int) bool {
	return start >= 0 && start <= end && end <= rawLen
}

func stepShapeValid(st CallStep) bool {
	if st.SetField != "" {
		return st.FieldValue != "" && st.Call == "" && st.Receiver == "" && len(st.Args) == 0 && len(st.Returns) == 0
	}
	return st.FieldValue == "" && st.Call != ""
}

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

// Verifies CallStep mutual exclusion between function-call steps and set_field steps.
func VerifyCallStepExclusiveForms(target, recv, arg, field, val string) {
	tm.Assume(target != "" && field != "" && val != "")
	callStep := CallStep{
		Receiver: recv,
		Call:     target,
		Args:     []string{arg},
		Returns:  []string{"r0"},
	}
	setStep := CallStep{
		SetField:   field,
		FieldValue: val,
	}
	hybridBad := CallStep{
		Call:       target,
		SetField:   field,
		FieldValue: val,
	}
	tm.Assert(stepShapeValid(callStep))
	tm.Assert(stepShapeValid(setStep))
	tm.Assert(!stepShapeValid(hybridBad))
}

// Verifies LiteralSpan non-negative length and sub-slice containment invariants.
func VerifyLiteralSpanWidth(start, end, rawLen int, val string) {
	tm.Assume(validSpanBounds(start, end, rawLen))
	span := LiteralSpan{Start: start, End: end, Value: val}
	width := span.End - span.Start
	tm.Assert(width >= 0 && width <= rawLen)
	tm.Assert((width == 0) == (span.Start == span.End))
}

// Verifies casesPresent named-bool pointer state transition (first vs duplicate cases).
func markCasesPresent(seen *casesPresent) bool {
	if *seen {
		return false
	}
	*seen = true
	return true
}

func VerifyCasesPresentTransition(initial casesPresent) {
	seen := initial
	firstOK := markCasesPresent(&seen)
	secondOK := markCasesPresent(&seen)
	tm.Assert(seen == true)
	tm.Assert(firstOK == (initial == false))
	tm.Assert(!secondOK)
}

// Counterexample + concrete playback on named bool `casesPresent` when already seen.
func VerifyCasesPresentDuplicateSat(seen casesPresent) {
	tm.Expect("sat")
	ok := markCasesPresent(&seen)
	tm.Assert(ok)
}

// Counterexample + concrete playback on out-of-bounds CallStep.Args index access.
func VerifyCallStepArgIndexBoundsSat(arg0 string, idx int) {
	tm.Expect("sat")
	st := CallStep{Call: "Quotient", Args: []string{arg0}}
	picked := st.Args[idx]
	tm.Assert(picked == arg0)
}

// Counterexample + concrete playback on CallStep missing FieldValue for SetField.
func VerifyCallStepMissingFieldValueSat(field, val string) {
	tm.Expect("sat")
	tm.Assume(field != "")
	st := CallStep{SetField: field, FieldValue: val}
	tm.Assert(stepShapeValid(st))
}
