package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
	"github.com/notJoon/tminus/internal/spec"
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

type cliOptions struct {
	specPath string
	coverage bool
	discover string
	scan     string
	harness  string
	id       string
	args     []string
}

func parseFlags(args []string, stderr io.Writer) (cliOptions, error) {
	flags := flag.NewFlagSet("tminus-lower", flag.ContinueOnError)
	flags.SetOutput(stderr)
	var opt cliOptions
	flags.StringVar(&opt.specPath, "spec", "", "path to .spec.json")
	flags.BoolVar(&opt.coverage, "coverage", false, "measure checked IR lowering for all functions in the listed package directories")
	flags.StringVar(&opt.discover, "discover", "", "discover proof inputs in a directory or ./... pattern")
	flags.StringVar(&opt.scan, "scan", "", "package directory to scan for safety violations")
	flags.StringVar(&opt.harness, "harness", "", "package directory containing Go harnesses")
	flags.StringVar(&opt.id, "spec-id", "", "select one verification spec")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return cliOptions{}, flag.ErrHelp
		}
		return cliOptions{}, flagError{err}
	}

	modes := 0
	for _, set := range []bool{opt.specPath != "", opt.coverage, opt.discover != "", opt.scan != "", opt.harness != ""} {
		if set {
			modes++
		}
	}
	// Positional arguments belong to -coverage, and -spec-id to -spec, -scan and -harness.
	if modes != 1 || (flags.NArg() > 0) != opt.coverage || opt.id != "" && (opt.coverage || opt.discover != "") {
		return cliOptions{}, errors.New("usage: tminus-lower -spec <spec.json> [-spec-id <id>] | -harness <dir> [-spec-id VerifyXxx] | -scan <dir> [-spec-id <function>] | -discover <pattern> | -coverage <dir>...")
	}
	opt.args = flags.Args()
	return opt, nil
}

func run(args []string, stdout, stderr io.Writer) error {
	opt, err := parseFlags(args, stderr)
	if err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return nil
		}
		return err
	}

	switch {
	case opt.coverage:
		return measureCoverage(opt.args, stdout)
	case opt.discover != "":
		return runDiscover(opt.discover, stdout)
	case opt.scan != "":
		return scanPackage(opt.scan, opt.id, stdout)
	case opt.harness != "":
		return runHarness(opt.harness, opt.id, stdout)
	default:
		return runSpec(opt.specPath, opt.id, stdout)
	}
}

func runDiscover(pattern string, out io.Writer) error {
	paths, err := frontend.DiscoverProofs(pattern)
	if err != nil {
		return err
	}
	return json.NewEncoder(out).Encode(paths)
}

func runHarness(dir, only string, out io.Writer) error {
	pkg, roots, err := frontend.LoadGoProofs(dir, only)
	if err != nil {
		return err
	}
	enc := json.NewEncoder(out)
	for _, root := range roots {
		prog, err := lower.Func(pkg, root, lower.ModeGoProof)
		if err := writeProgramRow(enc, frontend.FuncName(root), prog, err); err != nil {
			return err
		}
	}
	return nil
}

func runSpec(path, id string, out io.Writer) error {
	suite, err := spec.Load(path)
	if err != nil {
		return err
	}
	if id != "" {
		suite, err = suite.Filter(id)
		if err != nil {
			return err
		}
	}
	pkg, err := frontend.LoadSuite(suite)
	if err != nil {
		return err
	}
	draft, err := lower.Suite(pkg, suite)
	if err != nil {
		return err
	}
	checked, err := ircheck.Validate(draft)
	if err != nil {
		return err
	}
	return checked.WriteJSON(out)
}
