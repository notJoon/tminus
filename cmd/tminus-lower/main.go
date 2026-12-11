package main

import (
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
	id := flags.String("spec-id", "", "select one verification spec")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return nil
		}
		return flagError{err}
	}
	if *specPath == "" || flags.NArg() != 0 {
		return errors.New("usage: tminus-lower -spec <spec.json> [-spec-id <id>]")
	}
	suite, err := frontend.LoadSuiteSpec(*specPath)
	if err != nil {
		return err
	}
	if *id != "" {
		i := slices.IndexFunc(suite.Specs, func(s frontend.VerificationSpec) bool { return s.ID == *id })
		if i < 0 {
			return fmt.Errorf("unknown spec id %q", *id)
		}
		suite.Specs = suite.Specs[i : i+1]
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
