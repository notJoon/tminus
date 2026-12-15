# Harness specs: where specifications should live

Written 2026-12-14. This is the analysis behind the first item in the
[roadmap](ROADMAP.md): moving specs out of JSON and SMT-LIB into Go. It
surveys how other verifiers placed their specs, answers the objections that
kept comment annotations off the table, compares four candidate designs for
tminus, and fixes the first implementable slice.

## The problem

A spec today is a JSON case: declarations, steps, and predicates as SMT-LIB
strings using naming conventions (`pre_d`, `post_r`, `saved_i.X`). The format
works and is well tested, and it has three costs that keep anyone but the
author from using it.

1. Authoring. `(= (+ post_sum (* 18446744073709551616 post_carry)) (+ pre_x pre_y pre_c))`
   inside a JSON string is the normal case, not the worst one.
2. Staleness. Names in the spec are strings. A rename, a signature change or
   a removed field is only detected when tminus runs. Editor rename and
   find-references never see them.
3. Readability of counterexamples, which print SMT models keyed by the same
   conventions.

Comment annotations on functions (`//tminus:requires d != 0`) were
considered and set aside: they look wrong in Go, a function with many
conditions grows a comment block longer than its body, and a single-function
annotation cannot express the multi-call sequences that the JSON format
already handles.

## How other tools placed their specs

Execution below means the spec can be checked on a concrete run, as opposed
to being interpreted symbolically by the verifier.

| Tool | Where the spec lives and how it stays in sync | Keeping specs short | Execution and multi-call scenarios |
| --- | --- | --- | --- |
| [Dafny](https://dafny.org/dafny/DafnyRef/DafnyRef.html) | `requires`/`ensures` in `.dfy`, one frontend for program and spec. | Named predicates, ghost state, lemmas, `Valid()` convention, `{:autocontracts}`. | A method body sequences calls with intermediate asserts. Contracts are not runtime checks by default. |
| [Gobra](https://github.com/viperproject/gobra/blob/master/docs/tutorial.md) | `// @` comments in `.go`, or `.gobra` files. Gobra type-checks both against the Go code. | `pred` bundles state and permissions, pure and ghost functions. | Comments are inert to the Go compiler. Verified Go functions sequence calls. |
| [Frama-C ACSL](https://www.frama-c.com/download/acsl-1.15.pdf) | `/*@ ... */` in C or headers, or external files via the ACSL Importer plugin. | Predicates, logic functions, `axiomatic`, named behaviors, `assigns`. | [E-ACSL](https://www.frama-c.com/fc-plugins/e-acsl.html) compiles an executable subset to runtime checks. C driver functions sequence calls with labels. |
| [JML / OpenJML](https://www.openjml.org/tutorial/SpecificationFiles) | `//@` in Java or a parallel `.jml` file. OpenJML matches declarations. | Class invariants, model fields and methods, behavior cases, inherited contracts. | [RAC](https://www.openjml.org/tutorial/RACCompilation) compiles specs to runtime checks. |
| [SPARK](https://docs.adacore.com/spark2014-docs/html/ug/en/source/specification_features.html) | `Pre =>`/`Post =>` aspects on declarations in `.ads`. GNATprove shares GNAT's semantic analysis. | Expression functions, ghost code, type invariants, `Contract_Cases`, `'Old`. | Assertion policy enables runtime checks. |
| [Liquid Haskell](https://ucsd-progsys.github.io/liquidhaskell/specifications/) | `{-@ ... @-}` refinement comments, checked by a GHC plugin against the real bindings. | Refinement aliases, measures, abstract refinements, local inference. | Not inserted as runtime asserts. |
| [Prusti](https://viperproject.github.io/prusti-dev/user-guide/verify/predicate.html) | `#[requires]`/`#[ensures]` attribute macros, compiled with the Rust code. | `#[pure]`, `predicate!`, `old()`. | Plain builds do not enforce contracts. |
| [Creusot](https://guide.creusot.rs/basic_concepts/requires_ensures.html) | Contract attributes carrying Pearlite logic. | `#[logic]`, logical models of types, `snapshot!` for copyable logical values. | `snapshot!` between calls plus `proof_assert!` is the closest analogue to tminus snapshots. |
| [Verus](https://verus-lang.github.io/verus/guide/modes.html) | Extended Rust syntax inside `verus!`. | `spec fn`, `proof fn`, `exec fn` modes. | Ghost code is erased after verification. |
| [Kani](https://model-checking.github.io/kani/usage.html) | `#[kani::proof]` harness functions using `kani::any()`, `kani::assume`, `assert!`. Real Rust names and types. Separate [contracts API](https://model-checking.github.io/kani/crates/doc/kani/contracts/index.html) with `requires`, `ensures`, `proof_for_contract`, `stub_verified`. | Harness is plain Rust, helpers are plain functions. | `cargo test` does not explore `any()`. [Concrete playback](https://model-checking.github.io/kani/reference/experimental/concrete-playback.html) turns a counterexample into a unit test. |
| [CBMC](https://diffblue.github.io/cbmc/contracts-user-cli.html) | C harness with nondet inputs, `__CPROVER_assume`, `__CPROVER_assert`. Function contracts with enforce and replace modes. | C statements are the scenario. | Nondet has model-checker semantics only. |
| [Why3](https://why3.org/doc/manpages.html) | Standalone WhyML. SPARK and Frama-C WP generate Why from source rather than hand-translating. | Modules, logic functions, ghost values. | `why3 execute` supports runtime assertion checking. |
| [Gospel / Ortac](https://ocaml-gospel.github.io/gospel/faq) | `(*@ ... *)` in OCaml `.mli`. | Model fields on abstract types, logic functions, invariants. | [Ortac](https://github.com/ocaml-gospel/ortac) generates runtime wrappers and a QCheck-STM backend that drives call sequences from the interface model. |
| [Nagini](https://pm.inf.ethz.ch/publications/EilersMueller18.pdf) | `Requires(...)`, `Ensures(...)` as Python calls at the top of a function. | `@Predicate`, `@Pure`. | Contract calls are for static verification only. |
| [Eiffel](https://www.eiffel.org/doc/eiffel/Design_by_Contract_and_Assertions) | `require`/`ensure`/`invariant` are language constructs. | Named queries, class invariants, inheritance rules, `old`. | Assertion monitoring checks contracts at call boundaries. |
| [Hypothesis](https://hypothesis.readthedocs.io/en/latest/stateful.html), [rapid](https://pkg.go.dev/pgregory.net/rapid), [testing/quick](https://pkg.go.dev/testing/quick) | Properties are ordinary test functions. | Generators and helpers. | `RuleBasedStateMachine` and `T.Repeat` generate call sequences against a model and shrink failures. |

Two observations fall out of the table. The tools whose specs cannot drift
share one property: the spec is compiled by the same compiler as the code
(Dafny, SPARK, Prusti, Creusot, Kani). Comment-based tools (Gobra, ACSL,
JML, Liquid Haskell) all detect drift, but only when their own tool runs.
And the tools closest to what tminus already does, a fixed sequence of calls
checked over all inputs, are Kani and CBMC harnesses, not function contracts.

## The three objections

### Annotations get longer than the function

The cause determines the remedy.

| Cause | Remedy in other tools | Choice for tminus |
| --- | --- | --- |
| The same expression is repeated | Dafny predicates, Liquid Haskell measures, Prusti pure functions | A Go helper returning `bool`. The LCS spec's `bounded`, `part` and `before` become named functions reading real struct fields instead of positional slots. |
| Every method requires the same object state | JML, SPARK and Eiffel type or class invariants | Worth adding once repetition appears across methods of one type. Requires deciding when the invariant must hold. |
| Guarantees differ by input region | ACSL behaviors, JML behavior cases, SPARK `Contract_Cases` | Separate named harnesses sharing helpers. Exhaustiveness of the cases, if wanted, is a separate obligation. |
| The contract is simply larger than the implementation | JML `.jml`, SPARK `.ads`, Gospel `.mli` | A separate file beside the implementation, type-checked in the same package. File placement is a readability choice, type-checking is the sync choice. |
| The property is about time between calls | Kani and CBMC harnesses, Creusot snapshots | Save the value on one line, mutate on the next. No `saved_i.X` string to decode. |

### No different from an assert

The statement `Assert(r == 4)` says nothing about its scope. The difference
is who chooses the inputs and who can reuse the result.

| Mechanism | What it actually claims |
| --- | --- |
| Runtime assert | This run, at this line, with this value. |
| Property test | Every concrete input the generator picked. Strong at reproduction and shrinking. The guarantee is the sample. |
| Symbolic harness | The solver searches for a model of premises, path condition and the negated claim. `unsat` covers every modeled execution the premises allow. Abstract calls, loop bounds and safety settings define the scope, and tminus reports them. |
| Modular contract | When checking the implementation, premises are assumed and the postcondition proved for every allowed return. When checking a caller, the caller proves the premises and gets the postcondition. Kani's `proof_for_contract` and `stub_verified`, and CBMC's enforce and replace, make the role switch explicit. |

That the spec looks like an assert is a feature several tools built on
purpose. Eiffel, OpenJML RAC, E-ACSL and Ortac run the same contract as a
runtime check. Kani's concrete playback writes the counterexample into a unit
test. A harness in a Go test file can later get the same treatment: feed the
witness back in and run it under `go test`, and the report can distinguish a
counterexample found in the model from one reproduced natively.

The real limitation is different and should be stated. A harness proves a
property of that harness. It does not become a contract that callers of
`Quotient` get to assume. Today's JSON `contracts` constrain abstracted call
results and are assumptions, not proofs of the target. Modular contracts are a
separate design and not part of the first release.

### Specs go stale when code changes

Ranked by how early a rename or signature change is caught in ordinary
development, assuming CI verifies with the same build configuration.

| Rank | Binding | Catches | Still misses |
| --- | --- | --- | --- |
| 1 | Contract attached to the declaration in the same language | Function, parameter and type agreement, with tool-aware reference tracking. | Swapping two same-typed arguments, semantic changes, postconditions that are too weak. |
| 2 | Compiled harness calling the real target | Rename, incompatible signature and removed field become ordinary compile errors. gopls renames the harness along with the target. In practice the top rank for a Go project. | Changes that keep the call well-typed. No contract is generated for the target. |
| 3 | Comments or a separate spec file bound by a dedicated tool | Missing members and type errors, when the verifier runs. | Nothing on days when only the normal build ran. Editor rename does not reach into comments. |
| 4 | String names in a separate file | Nonexistent call names and wrong arity, when the verifier runs. tminus does this today. | References that remain valid but changed meaning: another field of the same type, `arg0`, positional array slots. |

Structural staleness is solved by Go object references plus CI type checking.
Semantic staleness is only caught by rerunning verification and keeping the
deliberately wrong `expect: "sat"` cases, which check that an over-strong
claim still has a counterexample.

## Candidate designs

| Criterion | A. Function comments plus JSON for sequences | B. Go harness functions | C. Separate Go-syntax DSL file | D. JSON with Go expressions |
| --- | --- | --- | --- | --- |
| Authoring and many conditions | Short API contracts read closest to the code. Many conditions pile above the implementation. Sequences need a second syntax. | A function wrapper even for one condition. Sequences reuse return values, locals and helpers directly. | Shortest possible with a purpose-built syntax. Users learn a new syntax and toolchain. | Lowest migration cost. New users still learn `decls`, `steps`, `returns` and JSON escaping. |
| Rename, signature change, removed field | Names inside comments need their own resolver and rename support. | Real object references. Full benefit of gopls and `go test`. | Good when type-checked with the package. Standard editors do not rename inside a foreign file type. | Fields inside expressions are checked. Call names, observe paths and contract keys stay strings. |
| Sequences and named predicates | Sequences in JSON. Two systems: Go helpers and `smt_defs`. | Ordinary Go. Shared properties are pure Go functions in the supported subset. | Expressible, but scope and semantics for each construct must be designed. | Groups and snapshots preserved. Named Go expressions need a helper-call lowering or a definition system. |
| Concrete execution as a test | Needs instrumentation or wrappers. | Pass concrete arguments to the same function. `Assume` and `Assert` need a runtime implementation. | Needs an interpreter or Go generation. | Needs a case runner with per-snapshot environments. |
| gofmt, goimports, gopls | Apply to surrounding Go, not inside comments. | Apply unchanged to a valid `_test.go`. | Apply to the Go subset. File recognition and import handling are extra work. | Do not operate inside JSON strings. |
| Production builds and external packages | No runtime leakage. Unowned dependencies still need JSON. | `*_tminus_test.go` is excluded from production builds and sees unexported members. Cannot be placed beside a package the project does not own. | `.tminus` is ignored by the Go build. `.spec.go` is a normal Go file and needs isolation. Easy to bind to external sources. | Unchanged from today. |
| Implementation cost given `internal/lower` | Medium to high: comment collection, contract scope, caller versus implementer obligations, consistency with JSON. | Medium: reuses statement lowering and the IR harness. Adds file discovery, root selection, intrinsic identification and counterexample variable mapping. | Medium to high, approaching B if the syntax is restricted to pure Go. | Low to medium for scalar expressions. `types.CheckExpr` needs a real scope, and snapshot naming, IR conversion and arithmetic semantics are separate work. |
| Counterexample locations | Comment offsets plus target position. | Exact AST position of the `Assert` argument and of the failing Go operation. Local values need explicit model bindings. | Original file in the `FileSet`, or an offset map if a virtual Go file is generated. | JSON field paths. Column inside the string needs escape-aware offset mapping. |

A becomes the better fit when the product's centre is publishing a premise
on each public function and proving it at every call site. C's strongest use
is specifying unexported members of an unowned package from an external file
with type safety. D is a reasonable compatibility step but too narrow to fix
authoring cost and tooling at once.

## Recommendation: B, with JSON retained for external packages

Specs are ordinary Go functions in `*_tminus_test.go` files in the target
package. Using the existing `Inner.Set` and `Op` from `testdata/structs`:

```go
func VerifySetTwice(x Op) {
    var i Inner
    i.Set(x)
    saved := i.X
    i.X = 0
    i.Set(7)

    tm.Assert(saved == x)
    tm.Assert(i.X == 7)
}
```

`x` ranges over all of `Op`. `saved` is a scalar copy, so it preserves the
value at that point. Each `Assert` on its own line identifies which property
failed. No `Any`, `Snapshot`, `observe` or snapshot prefix is needed. A
premise on the inputs goes in a `tm.Assume(...)` before the first call.

The main argument is that tminus already treats a call sequence, not a
function, as the unit of verification: `lowerSpec` in `internal/lower/spec.go`
turns a JSON case into one IR harness with `Choose`, `Assume`, `Call` and
`Assert`. Writing the harness in Go makes the unit the user reads the unit the
verifier runs.

JSON keeps three jobs: packages the project cannot add files to (GOROOT,
the module cache, as in the `net/http` and `x/tools` experiments), predicates
that need unbounded SMT integer arithmetic, and the snapshot, panic outcome,
`opaque_function` and contract features until the harness form has
equivalents and regression cases.

## First slice

1. **Discovery and entry point.** Find `*_tminus_test.go` files and their
   `VerifyXxx` functions in packages the project owns. Apply the package's
   real build constraints. Start with the same package name as the target,
   not an external `_test` package. Type-check the harness file with the
   production sources, and select only the harness and functions reachable
   from it as the verification root. A missing harness or an unmatched
   `--only` target is an error CI can see. `VerifyXxx` does not collide with
   `TestXxx(*testing.T)`. Discovery today skips `_test.go` by name in
   `internal/frontend/load.go`.
2. **Symbolic inputs and statements.** Bind supported scalar parameters and
   named scalar types to the existing `Choose`. Ship the verification API as
   a small importable Go package so the harness type-checks and gofmt works.
   Identify `Assume` and `Assert` by package path and `go/types` object, not
   by name, so aliased imports and user functions of the same name are
   distinguished. Locals, field writes and direct calls use existing lowering.
   `Any[T]()` can wait until a symbol must be introduced mid-body.
3. **Order of premises and claims.** Straight-line harnesses, leading
   `Assume`s over inputs, calls and assignments, trailing `Assert`s. Premises
   are side-effect-free supported expressions. Helpers return `bool`;
   asserting happens in the harness.
4. **Usable counterexamples.** Report the `file:line:col` of the failing
   `Assert` argument, the Go position of a failing safety operation, the
   harness inputs and the locals used in the claim. This is part of the
   definition of done, not a follow-up (see constraints below).
5. **Acceptance.** On `Quotient`: a correct claim is `unsat`, a wrong claim
   is `sat`, division by zero reports its Go position, a contradictory
   premise is `vacuous`. On the `Inner.Set` sequence above: the scalar
   intermediate value is checked. Deleting the target method or field
   produces a Go type error before verification. Standard `go test` compiles
   the harness file, and the tminus command verifies it symbolically.

## Constraints verified in the current code

These were checked on 2026-12-14 against `main` and shape the slice above.

- **`Assume` is a global guarded assumption.** `crates/vcgen/src/exec.rs`
  pushes `active => cond` into one assumption list, and
  `crates/smtenc/src/encode.rs` asserts the whole list before every
  obligation. This matches Kani and CBMC semantics. It also means an
  unconditionally reachable `Assume(false)` after an `Assert` makes the
  earlier assertion vacuous, which is why the first slice restricts premises
  to the head of the harness.
- **`Assume`, `Assert` and `Raw` are harness-only.** `internal/ircheck/stmt.go`
  rejects them outside the harness function. Helpers therefore return `bool`
  and do not assert.
- **The loader accepts absolute file paths but rejects files outside the
  module root.** `load` in `internal/frontend/load.go` joins relative names
  with the package directory and accepts absolute ones, but `sourceRelPath`
  errors on anything outside the root. Attaching an out-of-tree harness to a
  GOROOT package needs that check relaxed. Until then JSON covers external
  packages, which preserves criterion 13.
- **Scalar counterexample values come only from `Raw` bindings.** `vcgen`
  records model values for struct and pointer harness declarations and for
  abstract call results in `crates/vcgen/src/value.rs` and
  `crates/vcgen/src/call.rs`. A Go-expression `Assert` has no `Raw`, so the
  lowerer must emit explicit model bindings for scalar parameters and the
  locals an `Assert` reads, or the witness will show the failing line and
  nothing else.

## Migration from JSON

| Order | What moves | What to preserve |
| --- | --- | --- |
| 1 | Scalar single calls and straight-line multi-call cases in owned packages | Run both forms against the same case IDs and expected verdicts. For `sat` cases compare the failing obligation kind and that the witness breaks the claim, not the exact model values. |
| 2 | Scalar field observation, intermediate values, shared predicates | Start where `saved := i.X` is a faithful copy. Helpers are restricted to supported pure Go, or their bodies are verified. Silently abstracting a helper would weaken the spec. |
| 3 | Mathematical specs such as LCS | SMT `+` is unbounded, Go `+` wraps. `x+n <= 8` can change meaning when moved to Go. Rewrite with safe expressions and check equivalence, or keep the SMT form. Unowned targets also need the external-file binding. |
| 4 | Pointer and slice snapshots, `outcome: "panics"`, `opaque_function`, external contracts | JSON observe paths read zero through nil and outside a slice window; the Go equivalents trap. Keep these in JSON until the harness form has equivalent semantics and regression cases. |
| 5 | Native reproduction | Run the same harness body with concrete inputs. `Assume(false)` excludes the input, `Assert(false)` fails. Mark counterexamples that depend on abstract calls or interface models as not reproducible. |

The largest migration risk is proving a different property by rewriting an
SMT expression as a Go expression that looks the same.

## Sources

The survey draws on the public documentation linked in the table. It was
compiled with assistance from a code-reading agent run read-only over this
repository and the linked documents, then checked against the repository by
hand. No tool-specific experiments were run.
