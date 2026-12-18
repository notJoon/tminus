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
			if depth == 0 {
				topCount++
			}
			expectDepth = -1
			next, lit, err := scanSMTString(raw, i)
			if err != nil {
				return err
			}
			if predicate != nil {
				predicate.Literals = append(predicate.Literals, lit)
			}
			i = next
		case '|':
			if depth == 0 {
				topCount++
			}
			next, sym, err := scanSMTQuotedSymbol(raw, i)
			if err != nil {
				return err
			}
			if predicate != nil {
				predicate.Symbols[sym] = true
			}
			if err := checkHead(sym); err != nil {
				return err
			}
			i = next
		default:
			if depth == 0 {
				topCount++
			}
			next, sym := scanSMTSymbol(raw, i)
			if predicate != nil {
				predicate.Symbols[sym] = true
			}
			if err := checkHead(sym); err != nil {
				return err
			}
			i = next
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

func scanSMTString(raw string, start int) (int, LiteralSpan, error) {
	i := start + 1
	for i < len(raw) {
		if raw[i] != '"' {
			i++
			continue
		}
		if i+1 < len(raw) && raw[i+1] == '"' {
			i += 2
			continue
		}
		end := i + 1
		value := strings.ReplaceAll(raw[start+1:i], `""`, `"`)
		return end, LiteralSpan{Start: start, End: end, Value: value}, nil
	}
	return 0, LiteralSpan{}, fmt.Errorf("unterminated string literal in SMT expression: %q", raw)
}

func scanSMTQuotedSymbol(raw string, start int) (int, string, error) {
	for i := start + 1; i < len(raw); i++ {
		if raw[i] == '\\' {
			return 0, "", fmt.Errorf("backslash in quoted symbol in SMT expression: %q", raw)
		}
		if raw[i] == '|' {
			return i + 1, raw[start+1 : i], nil
		}
	}
	return 0, "", fmt.Errorf("unterminated quoted symbol in SMT expression: %q", raw)
}

func scanSMTSymbol(raw string, start int) (int, string) {
	i := start
	for i < len(raw) {
		c := raw[i]
		r, width := utf8.DecodeRuneInString(raw[i:])
		if unicode.IsSpace(r) || c == '(' || c == ')' || c == ';' || c == '"' || c == '|' {
			break
		}
		i += width
	}
	return i, raw[start:i]
}

// Validate checks every case and SMT predicate in s, returning a normalized copy
// ready for selection and lowering.
func (s *Suite) Validate() (*Suite, error) {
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
		c.ID = id
	}
	return nil
}

func validateCase(c *Case) error {
	cache := maps.Clone(c.predicates)
	if cache == nil {
		cache = make(map[string]*Predicate)
	}
	c.predicates = cache
	checkPred := func(text string) error {
		p, err := c.Predicate(text)
		if err != nil {
			return err
		}
		cache[text] = p
		return nil
	}

	if c.RecursionDepth != nil && *c.RecursionDepth < 0 {
		return fmt.Errorf("spec %s: negative recursion_depth", c.ID)
	}
	for name, exprs := range c.Contracts {
		for i, e := range exprs {
			if err := checkPred(e); err != nil {
				return fmt.Errorf("spec %s contracts[%s][%d]: %w", c.ID, name, i, err)
			}
		}
	}
	if err := normalizeCaseExpect(c); err != nil {
		return err
	}
	if !c.Outcome.Valid() {
		return fmt.Errorf("spec %s: invalid outcome %q", c.ID, c.Outcome)
	}
	for i, def := range c.SMTDefs {
		if err := validateSMTDef(def); err != nil {
			return fmt.Errorf("spec %s smt_defs[%d]: %w", c.ID, i, err)
		}
	}

	seenDecls, err := validateCaseDecls(c.ID, c.Decls)
	if err != nil {
		return err
	}
	for i, pre := range c.Preconditions {
		if err := checkPred(pre); err != nil {
			return fmt.Errorf("spec %s preconditions[%d]: %w", c.ID, i, err)
		}
	}
	if err := validateCaseSteps(c.ID, c.Steps, seenDecls); err != nil {
		return err
	}
	for i, post := range c.Postconditions {
		if err := checkPred(post); err != nil {
			return fmt.Errorf("spec %s postconditions[%d]: %w", c.ID, i, err)
		}
	}
	if len(c.Postconditions) == 0 && c.Outcome != OutcomePanics {
		return fmt.Errorf("spec %s: postconditions must not be empty", c.ID)
	}
	if c.MaxLoopUnroll < 0 {
		return fmt.Errorf("spec %s: negative max_loop_unroll %d", c.ID, c.MaxLoopUnroll)
	}
	if c.MaxLoopUnroll == 0 {
		c.MaxLoopUnroll = DefaultMaxLoopUnroll
	}
	if c.CheckSafety == nil {
		checkSafety := true
		c.CheckSafety = &checkSafety
	}
	return nil
}

func normalizeCaseExpect(c *Case) error {
	expect := ir.Expect(strings.ToLower(strings.TrimSpace(string(c.Expect))))
	if expect == "" {
		expect = ir.ExpectUnsat
	}
	if !expect.Valid() {
		return fmt.Errorf("spec %s: invalid expect %q", c.ID, c.Expect)
	}
	c.Expect = expect
	return nil
}

func validateCaseDecls(id string, decls []Decl) (map[string]bool, error) {
	seen := make(map[string]bool, len(decls))
	for i, d := range decls {
		if d.Name == "_" {
			return nil, fmt.Errorf("spec %s decls[%d].name: '_' is not a valid decl name", id, i)
		}
		if err := validateSMTIdent(d.Name); err != nil {
			return nil, fmt.Errorf("spec %s decls[%d].name: %w", id, i, err)
		}
		if seen[d.Name] {
			return nil, fmt.Errorf("spec %s decls[%d].name: duplicate decl %q", id, i, d.Name)
		}
		seen[d.Name] = true
	}
	return seen, nil
}

func validateCaseSteps(id string, steps []Step, seenDecls map[string]bool) error {
	labels := map[string]bool{"pre": true, "post": true}
	for i, st := range steps {
		switch {
		case st.SetField != "" && st.FieldValue == "":
			return fmt.Errorf("spec %s steps[%d]: set_field requires field_value", id, i)
		case st.FieldValue != "" && st.SetField == "":
			return fmt.Errorf("spec %s steps[%d]: field_value requires set_field", id, i)
		case st.SetField != "" && (st.Call != "" || st.Receiver != "" || len(st.Args)+len(st.Returns) > 0):
			return fmt.Errorf("spec %s steps[%d]: set_field cannot include call operands", id, i)
		case st.Call == "" && st.SetField == "":
			return fmt.Errorf("spec %s steps[%d]: missing call target", id, i)
		}
		if st.Snapshot != "" {
			if err := validateSMTIdent(st.Snapshot); err != nil {
				return fmt.Errorf("spec %s steps[%d].snapshot: %w", id, i, err)
			}
			if labels[st.Snapshot] {
				return fmt.Errorf("spec %s steps[%d]: reserved or duplicate snapshot %q", id, i, st.Snapshot)
			}
			labels[st.Snapshot] = true
		}
		for j, r := range st.Returns {
			if r == "" || r == "_" {
				continue
			}
			if err := validateSMTIdent(r); err != nil {
				return fmt.Errorf("spec %s steps[%d].returns[%d]: %w", id, i, j, err)
			}
		}
		if st.FieldValue != "" {
			if err := validateStepValue(st.FieldValue); err != nil {
				return fmt.Errorf("spec %s steps[%d].field_value: %w", id, i, err)
			}
		}
		for j, arg := range st.Args {
			if seenDecls[arg] {
				continue
			}
			if err := validateStepValue(arg); err != nil {
				return fmt.Errorf("spec %s steps[%d].args[%d]: %w", id, i, j, err)
			}
		}
	}
	return nil
}

// Conditions contains the parsed preconditions, postconditions and their symbol sets.
type Conditions struct {
	Pre, Post            []*Predicate
	Symbols, PostSymbols map[string]bool
	Reserved             map[string]bool // Includes contract-local binders.
}

// Conditions returns the parsed preconditions, postconditions and contract
// predicates of c, with Outcome panics adding the PostPanicked postcondition.
func (c *Case) Conditions() (Conditions, map[string][]*Predicate, error) {
	selected := Conditions{
		Symbols:     map[string]bool{},
		PostSymbols: map[string]bool{},
	}
	parse := func(texts []string, refs map[string]bool) ([]*Predicate, error) {
		var out []*Predicate
		for _, text := range texts {
			pred, err := c.Predicate(text)
			if err != nil {
				return nil, fmt.Errorf("spec %s: %w", c.ID, err)
			}
			maps.Copy(refs, pred.Symbols)
			out = append(out, pred)
		}
		return out, nil
	}
	var err error
	selected.Pre, err = parse(c.Preconditions, selected.Symbols)
	if err != nil {
		return Conditions{}, nil, err
	}
	posts := c.Postconditions
	if c.Outcome == OutcomePanics {
		posts = append(slices.Clip(posts), PostPanicked)
	}
	selected.Post, err = parse(posts, selected.PostSymbols)
	if err != nil {
		return Conditions{}, nil, err
	}
	maps.Copy(selected.Symbols, selected.PostSymbols)
	selected.Reserved = selected.Symbols
	if len(c.Contracts) == 0 {
		return selected, nil, nil
	}
	contracts := make(map[string][]*Predicate, len(c.Contracts))
	selected.Reserved = maps.Clone(selected.Symbols)
	for _, name := range slices.Sorted(maps.Keys(c.Contracts)) {
		contracts[name], err = parse(c.Contracts[name], selected.Reserved)
		if err != nil {
			return Conditions{}, nil, err
		}
	}
	return selected, contracts, nil
}
