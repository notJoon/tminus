package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

type flagError struct{ error }

func main() {
	if err := run(os.Args[1:], os.Stdout, os.Stderr); err != nil {
		if _, ok := err.(flagError); ok {
			os.Exit(2)
		}
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(args []string, stdout, stderr io.Writer) error {
	flags := flag.NewFlagSet("tminus-lower", flag.ContinueOnError)
	flags.SetOutput(stderr)
	specPath := flags.String("spec", "", "path to .spec.json")
	coverage := flags.Bool("coverage", false, "measure checked IR lowering for all functions in the listed package directories")
	discover := flags.String("discover", "", "discover proof inputs in a directory or ./... pattern")
	scan := flags.String("scan", "", "package directory to scan for safety violations")
	harness := flags.String("harness", "", "package directory containing Go harnesses")
	id := flags.String("spec-id", "", "select one verification spec")
	keep := flags.Bool("keep-going", false, "record each spec independently")
	out := flags.String("out", "", "empty output directory for -keep-going")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return nil
		}
		return flagError{err}
	}
	modes := 0
	for _, set := range []bool{*specPath != "", *coverage, *discover != "", *scan != "", *harness != ""} {
		if set {
			modes++
		}
	}
	// Positional arguments belong to -coverage, -keep-going and -out to -spec, and -spec-id to -spec, -scan and -harness.
	if modes != 1 || (flags.NArg() > 0) != *coverage || (*keep || *out != "") && *specPath == "" || *id != "" && (*coverage || *discover != "") {
		return errors.New("usage: tminus-lower -spec <spec.json> [-spec-id <id>] [-keep-going -out <dir>] | -harness <dir> [-spec-id VerifyXxx] | -scan <dir> [-spec-id <function>] | -discover <pattern> | -coverage <dir>...")
	}
	switch {
	case *coverage:
		return measureCoverage(flags.Args(), stdout)
	case *discover != "":
		paths, err := frontend.DiscoverProofs(*discover)
		if err != nil {
			return err
		}
		return json.NewEncoder(stdout).Encode(paths)
	case *scan != "":
		return scanPackage(*scan, *id, stdout)
	case *harness != "":
		pkg, roots, err := frontend.LoadHarnesses(*harness, *id)
		if err != nil {
			return err
		}
		enc := json.NewEncoder(stdout)
		for _, root := range roots {
			prog, err := lower.LowerHarness(pkg, root)
			if err := writeProgramRow(enc, root.Name.Name, prog, err); err != nil {
				return err
			}
		}
		return nil
	}
	load := frontend.LoadSuiteSpec
	if *keep {
		if *out == "" {
			return errors.New("-keep-going requires -out")
		}
		load = frontend.ReadSuiteSpec
	} else if *out != "" {
		return errors.New("-out requires -keep-going")
	}
	suite, loadErr := load(*specPath)
	if loadErr != nil && (!*keep || suite == nil) {
		return loadErr
	}
	if err := frontend.ValidateSuiteIDs(suite); err != nil {
		return err
	}
	if *id != "" {
		i := slices.IndexFunc(suite.Specs, func(s frontend.VerificationSpec) bool { return s.ID == *id })
		if i < 0 {
			return fmt.Errorf("unknown spec id %q", *id)
		}
		suite.Specs = suite.Specs[i : i+1]
	}
	if *keep {
		return lowerEach(suite, *specPath, *out, loadErr)
	}
	pkg, err := suite.LoadPackage()
	if err != nil {
		return err
	}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		return err
	}
	checked, err := ircheck.Check(draft)
	if err != nil {
		return err
	}
	return checked.WriteJSON(stdout)
}
