package spec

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

func validateSMTExpr(expr string) error { return parseSMTStructure(expr, false, nil) }
func validateSMTDef(def string) error   { return parseSMTStructure(def, true, nil) }

// Predicate retains the token boundaries established by SMT validation.
type Predicate struct {
	Text     string
	Symbols  map[string]bool
	Literals []LiteralSpan
}

// LiteralSpan records the byte range and unescaped value of an SMT string literal.
type LiteralSpan struct {
	Start, End int
	Value      string
}

// Predicate returns the validated Predicate for text, using c's cache when available.
func (c *Case) Predicate(text string) (*Predicate, error) {
	if p := c.predicates[text]; p != nil {
		return p, nil
	}
	p := &Predicate{Text: text, Symbols: make(map[string]bool)}
	if err := parseSMTStructure(text, false, p); err != nil {
		return nil, err
	}
	return p, nil
}

func parseSMTStructure(raw string, allowTopDefine bool, predicate *Predicate) error {
	if strings.TrimSpace(raw) == "" {
		return errors.New("empty SMT expression")
	}

	var (
		depth       int
		topCount    int
		topIsList   bool
		topHead     string
		expectDepth = 0 // check bare top-level symbols as well as list heads
	)
	checkHead := func(tok string) error {
		if expectDepth != depth {
			return nil
		}
		if depth == 1 && topHead == "" {
			topHead = tok
		}
		expectDepth = -1
		if depth == 1 && allowTopDefine && (tok == "define-fun" || tok == "define-sort") {
			return nil
		}
		if forbiddenSMTExprHeads[tok] {
			return fmt.Errorf("forbidden SMT command %q in spec expression", tok)
		}
		return nil
	}

	for i, n := 0, len(raw); i < n; {
		if r, width := utf8.DecodeRuneInString(raw[i:]); unicode.IsSpace(r) {
			i += width
			continue
		}
		switch raw[i] {
		case ';':
			return fmt.Errorf("SMT comments are not allowed in spec expressions: %q", raw)
		case '(':
			if depth == 0 {
				topCount++
				topIsList = true
			}
			depth++
			expectDepth = depth
			i++
		case ')':
			if expectDepth == depth {
				expectDepth = -1
			}
			depth--
			if depth < 0 {
				return fmt.Errorf("unbalanced closing ')' in SMT expression: %q", raw)
			}
			i++
		case '"':
			start := i
			if depth == 0 {
				topCount++
			}
			expectDepth = -1
			i++
			closed := false
			for i < n {
				if raw[i] == '"' {
					if i+1 < n && raw[i+1] == '"' {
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
				value := strings.ReplaceAll(raw[start+1:i-1], `""`, `"`)
				predicate.Literals = append(predicate.Literals, LiteralSpan{start, i, value})
			}
		case '|':
			if depth == 0 {
				topCount++
			}
			start := i + 1
			i++
			closed := false
			for i < n {
				if raw[i] == '\\' {
					return fmt.Errorf("backslash in quoted symbol in SMT expression: %q", raw)
				}
				if raw[i] == '|' {
					sym := raw[start:i]
					if predicate != nil {
						predicate.Symbols[sym] = true
					}
					if err := checkHead(strings.ToLower(sym)); err != nil {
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
		default:
			if depth == 0 {
				topCount++
			}
			start := i
			for i < n {
				c := raw[i]
				r, width := utf8.DecodeRuneInString(raw[i:])
				if unicode.IsSpace(r) || c == '(' || c == ')' || c == ';' || c == '"' || c == '|' {
					break
				}
				i += width
			}
			sym := raw[start:i]
			if predicate != nil {
				predicate.Symbols[sym] = true
			}
			if err := checkHead(strings.ToLower(sym)); err != nil {
				return err
			}
		}
	}

	if depth != 0 {
		return fmt.Errorf("unbalanced '(' in SMT expression (remaining depth %d): %q", depth, raw)
	}
	if topCount != 1 {
		return fmt.Errorf("expected 1 top-level SMT expression, found %d in %q", topCount, raw)
	}
	if allowTopDefine && (!topIsList || (topHead != "define-fun" && topHead != "define-sort")) {
		return fmt.Errorf("smt_defs entry must be a single (define-fun ...) or (define-sort ...), got %q", raw)
	}
	return nil
}

// Validate checks every case and SMT predicate in s, returning a normalized copy
// ready for selection and lowering.
func (s *Suite) Validate() (*Suite, error) {
	if s == nil {
		return nil, errors.New("nil Suite")
	}
	suite := *s
	suite.Specs = slices.Clone(s.Specs)
	if err := validateSuiteIDs(&suite); err != nil {
		return nil, err
	}
	for i, def := range suite.SMTDefs {
		if err := validateSMTDef(def); err != nil {
			return nil, fmt.Errorf("suite.smt_defs[%d]: %w", i, err)
		}
	}
	for i := range suite.Specs {
		if err := validateCase(&suite.Specs[i]); err != nil {
			return nil, err
		}
	}
	return &suite, nil
}

func validateSuiteIDs(suite *Suite) error {
	if len(suite.Specs) == 0 {
		return errors.New("suite specs must not be empty")
	}
	seenIDs := make(map[string]bool, len(suite.Specs))
	for i := range suite.Specs {
		c := &suite.Specs[i]
		path := c.sourcePath
		if path == "" {
			path = fmt.Sprintf("specs[%d]", i)
		}
		id := strings.TrimSpace(c.ID)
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

func validateCase(c *Case) error {
	cache := maps.Clone(c.predicates)
	if cache == nil {
		cache = make(map[string]*Predicate)
	}
	c.predicates = cache
	predicate := func(text string) error {
		p, err := c.Predicate(text)
		if err == nil {
			cache[text] = p
		}
		return err
	}
	if c.RecursionDepth != nil && *c.RecursionDepth < 0 {
		return fmt.Errorf("spec %s: negative recursion_depth", c.ID)
	}
	for name, exprs := range c.Contracts {
		for i, e := range exprs {
			if err := predicate(e); err != nil {
				return fmt.Errorf("spec %s contracts[%s][%d]: %w", c.ID, name, i, err)
			}
		}
	}
	expect := ir.Expect(strings.ToLower(strings.TrimSpace(string(c.Expect))))
	if expect == "" {
		expect = ir.ExpectUnsat
	}
	if !expect.Valid() {
		return fmt.Errorf("spec %s: invalid expect %q", c.ID, c.Expect)
	}
	c.Expect = expect
	if !c.Outcome.Valid() {
		return fmt.Errorf("spec %s: invalid outcome %q", c.ID, c.Outcome)
	}
	for i, def := range c.SMTDefs {
		if err := validateSMTDef(def); err != nil {
			return fmt.Errorf("spec %s smt_defs[%d]: %w", c.ID, i, err)
		}
	}
	seenDecls := make(map[string]bool, len(c.Decls))
	for i, d := range c.Decls {
		if err := validateSMTIdent(d.Name); err != nil {
			return fmt.Errorf("spec %s decls[%d].name: %w", c.ID, i, err)
		}
		if seenDecls[d.Name] {
			return fmt.Errorf("spec %s decls[%d].name: duplicate decl %q", c.ID, i, d.Name)
		}
		seenDecls[d.Name] = true
	}
	for i, pre := range c.Preconditions {
		if err := predicate(pre); err != nil {
			return fmt.Errorf("spec %s preconditions[%d]: %w", c.ID, i, err)
		}
	}
	labels := map[string]bool{"pre": true, "post": true}
	for i, st := range c.Steps {
		switch {
		case st.SetField != "" && st.FieldValue == "":
			return fmt.Errorf("spec %s steps[%d]: set_field requires field_value", c.ID, i)
		case st.FieldValue != "" && st.SetField == "":
			return fmt.Errorf("spec %s steps[%d]: field_value requires set_field", c.ID, i)
		case st.SetField != "" && (st.Call != "" || st.Receiver != "" || len(st.Args)+len(st.Returns) > 0):
			return fmt.Errorf("spec %s steps[%d]: set_field cannot include call operands", c.ID, i)
		case st.Call == "" && st.SetField == "":
			return fmt.Errorf("spec %s steps[%d]: missing call target", c.ID, i)
		}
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
					return fmt.Errorf("spec %s steps[%d].returns[%d]: %w", c.ID, i, j, err)
				}
			}
		}
		if st.FieldValue != "" {
			if err := validateStepValue(st.FieldValue); err != nil {
				return fmt.Errorf("spec %s steps[%d].field_value: %w", c.ID, i, err)
			}
		}
		for j, arg := range st.Args {
			if !seenDecls[arg] {
				if err := validateStepValue(arg); err != nil {
					return fmt.Errorf("spec %s steps[%d].args[%d]: %w", c.ID, i, j, err)
				}
			}
		}
	}
	for i, post := range c.Postconditions {
		if err := predicate(post); err != nil {
			return fmt.Errorf("spec %s postconditions[%d]: %w", c.ID, i, err)
		}
	}
	return nil
}
