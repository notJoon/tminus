package main

import (
	"flag"
	"fmt"
	"os"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

func main() {
	specPath := flag.String("spec", "", "path to .spec.json")
	flag.Parse()

	if *specPath == "" || flag.NArg() != 0 {
		fmt.Fprintln(os.Stderr, "usage: tminus-lower -spec <spec.json>")
		os.Exit(1)
	}

	if err := run(*specPath); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(specPath string) error {
	suite, err := frontend.LoadSuiteSpec(specPath)
	if err != nil {
		return err
	}
	pkg, err := frontend.Load(suite.PackageDir, suite.Files)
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
	return checked.WriteJSON(os.Stdout)
}
