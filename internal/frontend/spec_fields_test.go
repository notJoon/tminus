package frontend

import (
	"os"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"testing"
)

func TestDocumentedSpecFields(t *testing.T) {
	doc, err := os.ReadFile("../../specification.md")
	if err != nil {
		t.Fatal(err)
	}
	field := regexp.MustCompile("`([^`]+)`")
	for _, obj := range []any{SuiteSpec{}, VerificationSpec{}, DeclSpec{}, CallStep{}} {
		typ := reflect.TypeOf(obj)
		var actual, documented []string
		for f := range typ.Fields() {
			if name, _, _ := strings.Cut(f.Tag.Get("json"), ","); name != "" {
				actual = append(actual, name)
			}
		}
		for line := range strings.Lines(string(doc)) {
			if strings.HasPrefix(line, "| "+typ.Name()+" |") {
				for _, m := range field.FindAllStringSubmatch(line, -1) {
					documented = append(documented, m[1])
				}
			}
		}
		slices.Sort(actual)
		slices.Sort(documented)
		if !slices.Equal(actual, documented) {
			t.Errorf("%s: struct %v, docs %v", typ, actual, documented)
		}
	}
}
