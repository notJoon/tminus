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
	if *coverage {
		if *discover != "" || *scan != "" || *specPath != "" || *harness != "" || *keep || *out != "" || *id != "" || flags.NArg() == 0 {
			return errors.New("usage: tminus-lower -coverage <package directory>...")
		}
		return measureCoverage(flags.Args(), stdout)
	}
	if *discover != "" {
		if *scan != "" || *specPath != "" || *harness != "" || *keep || *out != "" || *id != "" || flags.NArg() != 0 {
			return errors.New("usage: tminus-lower -discover <package pattern>")
		}
		paths, err := frontend.DiscoverProofs(*discover)
		if err != nil {
			return err
		}
		return json.NewEncoder(stdout).Encode(paths)
	}
	if *scan != "" {
		if *harness != "" || *specPath != "" || *keep || *out != "" || flags.NArg() != 0 {
			return errors.New("usage: tminus-lower -scan <package directory> [-spec-id <function>]")
		}
		return scanPackage(*scan, *id, stdout)
	}
	if *harness != "" {
		if *specPath != "" || *keep || *out != "" || flags.NArg() != 0 {
			return errors.New("usage: tminus-lower -harness <package directory> [-spec-id VerifyXxx]")
		}
		pkg, roots, err := frontend.LoadHarnesses(*harness, *id)
		if err != nil {
			return err
		}
		draft, err := lower.LowerHarnesses(pkg, roots)
		if err != nil {
			return err
		}
		checked, err := ircheck.Check(draft)
		if err != nil {
			return err
		}
		return checked.WriteJSON(stdout)
	}
	if *specPath == "" || flags.NArg() != 0 {
		return errors.New("usage: tminus-lower -spec <spec.json> [-spec-id <id>] [-keep-going -out <dir>]")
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
