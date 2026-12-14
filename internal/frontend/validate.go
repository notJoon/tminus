package frontend

import (
	"errors"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/notJoon/tminus/internal/ir"
)

var forbiddenSMTExprHeads = func() map[string]bool {
	m := make(map[string]bool)
	for _, h := range strings.Fields(
		"check-sat check-sat-assuming check-sat-using exit reset reset-assertions push pop " +
			"assert declare-const define-const declare-fun declare-sort declare-datatypes " +
			"declare-datatype define-fun define-fun-rec define-funs-rec define-sort " +
			"set-logic set-option set-info get-model get-value get-proof get-unsat-core " +
			"get-unsat-assumptions get-assertions get-assignment get-info get-option " +
			"echo include eval simplify apply",
	) {
		m[h] = true
	}
	return m
}()

func validateSMTIdent(name string) error {
	if name == "" {
		return errors.New("empty identifier")
	}
	if name[0] >= '0' && name[0] <= '9' {
		return fmt.Errorf("identifier %q must not start with a digit", name)
	}
	for _, r := range name {
		if !(r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' ||
			strings.ContainsRune("~!@$%^&*_-+=<>.?/", r)) {
			return fmt.Errorf("invalid character %q in identifier %q", r, name)
		}
	}
	return nil
}

func validateStepValue(expr string) error {
	if strings.HasPrefix(expr, `"`) {
		_, err := strconv.Unquote(expr)
		return err
	}
	return validateSMTExpr(expr)
}

func validateSMTExpr(expr string) error {
	return parseAndValidateSMTStructure(expr, false, nil)
}

func validateSMTDef(def string) error {
	return parseAndValidateSMTStructure(def, true, nil)
}

// Predicate retains the token boundaries established by SMT validation.
type Predicate struct {
	Text     string
	Symbols  map[string]bool
	Literals []LiteralSpan
}

type LiteralSpan struct {
	Start, End int
	Value      string
}

func (vs *VerificationSpec) Predicate(text string) (*Predicate, error) {
	if p := vs.predicates[text]; p != nil {
		return p, nil
	}
	p := &Predicate{Text: text, Symbols: make(map[string]bool)}
	if err := parseAndValidateSMTStructure(text, false, p); err != nil {
		return nil, err
	}
	return p, nil
}

func parseAndValidateSMTStructure(raw string, allowTopDefine bool, predicate *Predicate) error {
	s := raw
	if strings.TrimSpace(s) == "" {
		return errors.New("empty SMT expression")
	}

	depth := 0
	topCount := 0
	topIsList := false
	topHead := ""

	i := 0
	n := len(s)
	expectHeadAtDepth := -1
	checkHead := func(tok string) error {
		if expectHeadAtDepth != depth {
			return nil
		}
		if depth == 1 && topHead == "" {
			topHead = tok
		}
		expectHeadAtDepth = -1
		if depth == 1 && allowTopDefine && (tok == "define-fun" || tok == "define-sort") {
			return nil
		}
		if forbiddenSMTExprHeads[tok] {
			return fmt.Errorf("forbidden SMT command %q in spec expression", tok)
		}
		return nil
	}

	for i < n {
		ch := s[i]
		if r, width := utf8.DecodeRuneInString(s[i:]); unicode.IsSpace(r) {
			i += width
			continue
		}
		if ch == ';' {
			return fmt.Errorf("SMT comments are not allowed in spec expressions: %q", raw)
		}
		if ch == '(' {
			if depth == 0 {
				topCount++
				topIsList = true
			}
			depth++
			expectHeadAtDepth = depth
			i++
			continue
		}
		if ch == ')' {
			if expectHeadAtDepth == depth {
				expectHeadAtDepth = -1
			}
			depth--
			if depth < 0 {
				return fmt.Errorf("unbalanced closing ')' in SMT expression: %q", raw)
			}
			i++
			continue
		}
		if ch == '"' {
			start := i
			if depth == 0 {
				topCount++
			}
			expectHeadAtDepth = -1
			i++
			closed := false
			for i < n {
				if s[i] == '"' {
					if i+1 < n && s[i+1] == '"' {
						i += 2
						continue
					}
					i++
					closed = true
					break
				}
				i++
			}
			if !closed {
				return fmt.Errorf("unterminated string literal in SMT expression: %q", raw)
			}
			if predicate != nil {
				value := strings.ReplaceAll(s[start+1:i-1], `""`, `"`)
				predicate.Literals = append(predicate.Literals, LiteralSpan{start, i, value})
			}
			continue
		}
		if ch == '|' {
			if depth == 0 {
				topCount++
			}
			start := i + 1
			i++
			closed := false
			for i < n {
				if s[i] == '\\' {
					return fmt.Errorf("backslash in quoted symbol in SMT expression: %q", raw)
				}
				if s[i] == '|' {
					if predicate != nil {
						predicate.Symbols[s[start:i]] = true
					}
					if err := checkHead(strings.ToLower(s[start:i])); err != nil {
						return err
					}
					i++
					closed = true
					break
				}
				i++
			}
			if !closed {
				return fmt.Errorf("unterminated quoted symbol in SMT expression: %q", raw)
			}
			continue
		}

		if depth == 0 {
			topCount++
		}
		start := i
		for i < n {
			c := s[i]
			r, width := utf8.DecodeRuneInString(s[i:])
			if unicode.IsSpace(r) || c == '(' || c == ')' || c == ';' || c == '"' || c == '|' {
				break
			}
			i += width
		}
		if predicate != nil {
			predicate.Symbols[s[start:i]] = true
		}
		tok := strings.ToLower(s[start:i])
		if expectHeadAtDepth != depth && depth == 0 && forbiddenSMTExprHeads[tok] {
			return fmt.Errorf("forbidden SMT command %q in spec expression", tok)
		}
		if err := checkHead(tok); err != nil {
			return err
		}
	}

	if depth != 0 {
		return fmt.Errorf("unbalanced '(' in SMT expression (remaining depth %d): %q", depth, raw)
	}
	if topCount != 1 {
		return fmt.Errorf("expected 1 top-level SMT expression, found %d in %q", topCount, raw)
	}
	if allowTopDefine {
		if !topIsList || (topHead != "define-fun" && topHead != "define-sort") {
			return fmt.Errorf("smt_defs entry must be a single (define-fun ...) or (define-sort ...), got %q", raw)
		}
	}
	return nil
}

// Validated returns a suite whose predicates are ready for selection and lowering.
func (s *SuiteSpec) Validated() (*SuiteSpec, error) {
	suite := *s
	suite.Specs = slices.Clone(s.Specs)
	if err := ValidateSuiteIDs(&suite); err != nil {
		return nil, err
	}

	for i, def := range suite.SMTDefs {
		if err := validateSMTDef(def); err != nil {
			return nil, fmt.Errorf("suite.smt_defs[%d]: %w", i, err)
		}
	}
	for i := range suite.Specs {
		if err := validateSpec(&suite.Specs[i]); err != nil {
			return nil, err
		}
	}
	return &suite, nil
}

// ValidateSuiteIDs checks the requested inventory.
func ValidateSuiteIDs(suite *SuiteSpec) error {
	if len(suite.Specs) == 0 {
		return errors.New("suite specs must not be empty")
	}
	seenIDs := make(map[string]bool, len(suite.Specs))
	for i := range suite.Specs {
		spec := &suite.Specs[i]
		path := spec.sourcePath
		if path == "" {
			path = fmt.Sprintf("specs[%d]", i)
		}
		id := strings.TrimSpace(spec.ID)
		if id == "" {
			return fmt.Errorf("%s: missing id", path)
		}
		if seenIDs[id] {
			return fmt.Errorf("%s: duplicate spec id %q", path, id)
		}
		seenIDs[id] = true
	}
	return nil
}

func validateSpec(vs *VerificationSpec) error {
	cache := maps.Clone(vs.predicates)
	if cache == nil {
		cache = make(map[string]*Predicate)
	}
	vs.predicates = cache
	predicate := func(text string) error {
		p, err := vs.Predicate(text)
		if err == nil {
			cache[text] = p
		}
		return err
	}
	if vs.RecursionDepth != nil && *vs.RecursionDepth < 0 {
		return fmt.Errorf("spec %s: negative recursion_depth", vs.ID)
	}
	for name, exprs := range vs.Contracts {
		for i, e := range exprs {
			if err := predicate(e); err != nil {
				return fmt.Errorf("spec %s contracts[%s][%d]: %w", vs.ID, name, i, err)
			}
		}
	}
	expect := strings.ToLower(strings.TrimSpace(vs.Expect))
	if expect == "" {
		expect = "unsat"
	}
	if !ir.ValidExpect(expect) {
		return fmt.Errorf("spec %s: invalid expect %q", vs.ID, vs.Expect)
	}
	vs.Expect = expect
	switch vs.Outcome {
	case "", "returns", "any", "panics":
	default:
		return fmt.Errorf("spec %s: invalid outcome %q", vs.ID, vs.Outcome)
	}
	for i, def := range vs.SMTDefs {
		if err := validateSMTDef(def); err != nil {
			return fmt.Errorf("spec %s smt_defs[%d]: %w", vs.ID, i, err)
		}
	}
	seenDecls := make(map[string]bool, len(vs.Decls))
	for i, d := range vs.Decls {
		if err := validateSMTIdent(d.Name); err != nil {
			return fmt.Errorf("spec %s decls[%d].name: %w", vs.ID, i, err)
		}
		if seenDecls[d.Name] {
			return fmt.Errorf("spec %s decls[%d].name: duplicate decl %q", vs.ID, i, d.Name)
		}
		seenDecls[d.Name] = true
		if d.LenSym != "" {
			if err := validateSMTExpr(d.LenSym); err != nil {
				return fmt.Errorf("spec %s decls[%d].len_sym: %w", vs.ID, i, err)
			}
		}
	}
	for i, pre := range vs.Preconditions {
		if err := predicate(pre); err != nil {
			return fmt.Errorf("spec %s preconditions[%d]: %w", vs.ID, i, err)
		}
	}
	labels := map[string]bool{"pre": true, "post": true}
	for i, st := range vs.Steps {
		if st.Snapshot != "" {
			if err := validateSMTIdent(st.Snapshot); err != nil {
				return fmt.Errorf("steps[%d].snapshot: %w", i, err)
			}
			if labels[st.Snapshot] {
				return fmt.Errorf("steps[%d]: reserved or duplicate snapshot %q", i, st.Snapshot)
			}
			labels[st.Snapshot] = true
		}

		for j, r := range st.Returns {
			if r != "" && r != "_" {
				if err := validateSMTIdent(r); err != nil {
					return fmt.Errorf("spec %s steps[%d].returns[%d]: %w", vs.ID, i, j, err)
				}
			}
		}
		if st.CloneTo != "" {
			if err := validateSMTIdent(st.CloneTo); err != nil {
				return fmt.Errorf("spec %s steps[%d].clone_to: %w", vs.ID, i, err)
			}
		}
		for _, f := range []struct {
			name string
			expr string
		}{
			{"slot_index", st.SlotIndex},
			{"slot_value", st.SlotValue},
			{"field_value", st.FieldValue},
		} {
			if f.expr != "" {
				validate := validateSMTExpr
				if f.name == "field_value" {
					validate = validateStepValue
				}
				if err := validate(f.expr); err != nil {
					return fmt.Errorf("spec %s steps[%d].%s: %w", vs.ID, i, f.name, err)
				}
			}
		}
		for j, arg := range st.Args {
			if seenDecls[arg] {
				continue
			}
			if err := validateStepValue(arg); err != nil {
				return fmt.Errorf("spec %s steps[%d].args[%d]: %w", vs.ID, i, j, err)
			}
		}
	}
	for i, post := range vs.Postconditions {
		if err := predicate(post); err != nil {
			return fmt.Errorf("spec %s postconditions[%d]: %w", vs.ID, i, err)
		}
	}
	return nil
}
