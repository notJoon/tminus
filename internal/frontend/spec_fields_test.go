package frontend

import (
	"os"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func TestDocumentedSpecFields(t *testing.T) {
	doc, err := os.ReadFile("../../docs/specification.md")
	if err != nil {
		t.Fatal(err)
	}

	var expected []string
	for owner, obj := range map[string]any{
		"Suite": SuiteSpec{}, "Case": VerificationSpec{},
		"Declaration": DeclSpec{}, "Step": CallStep{},
	} {
		for f := range reflect.TypeOf(obj).Fields() {
			if name, _, _ := strings.Cut(f.Tag.Get("json"), ","); name != "" {
				expected = append(expected, owner+"."+name)
			}
		}
	}
	expected = append(expected, "Group.cases", "Group.decls", "Group.steps")

	sections := map[string]string{
		"### Suite fields": "Suite", "### Grouped cases": "Group", "## Case fields": "Case",
		"### Declarations": "Declaration", "### Verification bounds": "Case", "## Steps": "Step",
	}
	var documented []string
	var owner string
	var fieldTable bool
	for line := range strings.Lines(string(doc)) {
		line = strings.TrimSpace(line)
		if section, ok := sections[line]; ok {
			owner = section
		} else if strings.HasPrefix(line, "## ") {
			owner = ""
		}
		if !strings.HasPrefix(line, "|") {
			fieldTable = false
			continue
		}
		if line == "| Field | Type | Default | Description |" {
			fieldTable = true
			continue
		}
		if fieldTable && strings.HasPrefix(line, "| `") {
			name, _, _ := strings.Cut(line[len("| `"):], "`")
			// Compatibility rows qualify each field with its original owner.
			if owner != "" {
				name = owner + "." + name
			}
			documented = append(documented, name)
		}
	}
	slices.Sort(expected)
	slices.Sort(documented)
	if !slices.Equal(expected, documented) {
		t.Errorf("expected fields %v, documented %v", expected, documented)
	}
}
