# Verification specification

A suite contains `specs`, each defining a sequence of steps and properties to verify. Predicates use SMT-LIB syntax.

A `specs` entry can define one case directly or group cases in a nonempty `cases` array. Only `decls` and `steps` can be shared. Each child inherits those fields and supplies its own ID, predicates and options.

## Example

Save this suite in the repository root. Both cases call `Wrapper(x)` and `External(x)` and check that their results agree. The second case leaves the imported identity function unconstrained, so the solver can produce a counterexample.

```json
{
  "package_dir": "testdata/boundaries",
  "specs": [
    {
      "decls": [{"name": "x", "type": "int"}],
      "steps": [
        {"call": "Wrapper", "args": ["x"], "returns": ["a"]},
        {"call": "External", "args": ["x"], "returns": ["b"]}
      ],
      "cases": [
        {
          "id": "Identity_boundaries",
          "opaque": ["Hidden"],
          "contracts": {
            "Hidden": ["(= result0 arg0)"],
            "example.org/dep.Identity": ["(= result0 arg0)"]
          },
          "postconditions": ["(= post_a post_b)"],
          "expect": "unsat"
        },
        {
          "id": "Identity_without_import_contract",
          "opaque": ["Hidden"],
          "contracts": {"Hidden": ["(= result0 arg0)"]},
          "postconditions": ["(= post_a post_b)"],
          "expect": "sat"
        }
      ]
    }
  ]
}
```

## Spec fields

| Field | Description |
| --- | --- |
| `id` | Spec identifier. |
| `decls` | Symbolic declarations, e.g. `{"name":"x","type":"int"}`. |
| `preconditions` | Assumptions on the initial state. |
| `steps` | Ordered calls or field assignments. |
| `observe` | Additional field paths to expose in predicates. |
| `postconditions` | Properties to check on the selected outcomes. |
| `outcome` | `returns` (default), `any`, or `panics`. |
| `opaque` | Functions or methods modeled with fresh results. |
| `opaque_function` | Functions or methods modeled as deterministic, read-only functions. |
| `contracts` | Predicates assumed at abstract call boundaries. |
| `recursion_depth` | Additional active invocations per function before abstraction (default: 2). |
| `expect` | Expected verdict (default: `unsat`). |

## Steps and state

A call step uses `call`, `args`, and `returns`. A field assignment uses `set_field` and `field_value`, for example `{"set_field":"m.Inner.X","field_value":"3"}`. Field values may be matching declarations or supported literals. Writing through nil is a safety violation.

Predicates refer to state using `pre_` and `post_` prefixes. A step with `"snapshot": "linked"` captures the same values under the `linked_` prefix immediately after that step. Snapshot labels must be unique.

Use `observe` to expose paths such as `m.Inner.X`, `m.Bytes[1]`, and `m.Next`. Array indices must be in-range constants and become dot-separated decimal indices in SMT symbols, e.g. `post_m.Bytes.1`.

### Value representation

- Scalars bind directly; arrays support SMT `select`.
- Pointers bind to integer object IDs; zero denotes nil. Pointer declarations allocate fresh objects.
- Structs start with symbolic scalar and array fields and nil pointer fields. Observing through nil yields the pointee's zero value.
- Whole-struct snapshots compare by value using integer arrays in declaration and array-index order (Booleans are 0 or 1). String fields require individual observation.
- Strings support equality and inequality, including symbolic values outside the mentioned literals. Identical bytes denote identical values. Use SMT-LIB string literals in predicates (double embedded quotes), and double-quoted Go literals in step arguments and field assignments. JSON escaping still applies. String length, ordering, concatenation, indexing, slicing, and iteration are unsupported.

### Outcomes

| Outcome | Behavior |
| --- | --- |
| `returns` | Checks normal returns; explicit panic is a counterexample when safety checking is enabled. |
| `any` | Checks both normal returns and explicit panics. |
| `panics` | Also requires `post_panicked` to be true. |

Panic arguments are evaluated in Go evaluation order. A panic preserves completed writes, skips subsequent steps, and zeroes results of the panicking and skipped calls. Earlier completed results are preserved. Later snapshots see the panic state. Other runtime traps retain their safety obligations.

## Call boundaries

Imported calls (except modeled intrinsics), explicitly opaque calls, and recursive calls beyond the configured depth are abstracted. Abstract calls assume normal return and an unchanged heap, including memory reachable through arguments.

- `opaque`: produces fresh, type-constrained results on each call.
- `opaque_function`: produces deterministic results from arguments, receiver, pointer identities, and reachable memory. Requires a finite layout with integer, Boolean, or string leaves; recursive types, interfaces, slices, and function inputs are unsupported. A target cannot appear in both modes.

Symbolic pointer results and slice headers are unsupported at abstract boundaries.

Local targets use `F` or `T.M` (declaring receiver type). Imported contracts use full names such as `example.org/dep.F` or `(*example.org/dep.T).M`.

Contracts are Boolean SMT-LIB predicates over `arg0`, `arg1`, … and `result0`, `result1`, …. For methods, `arg0` is the receiver. Contracts are assumed whenever their target is abstracted, including recursion cutoffs. Unused contracts fail the spec; omitted contracts leave results unconstrained within their types.

## Interfaces

Interface declarations have symbolic dynamic types and payloads. The suite-level `implementors` map optionally defines concrete candidates, for example `{"Node":["Low","High","*Leaf"]}`. Candidates must be distinct implementations of the interface. Otherwise, candidates are inferred from selected declarations (including supported basic types for empty interfaces).

- One to eight candidates: dispatch to concrete methods. Results are conditional on the candidate set when symbolic interface inputs or interface-typed assertions are used.
- Zero or more than eight candidates: use an open interface summary with fresh results and unchanged heap. Method contracts may constrain those results.
- Interface tags use zero for nil and one-based candidate indices (explicit list order, or inferred qualified type order). Open interfaces use opaque nonnegative tags. Boxed nil pointers retain their concrete type tag.
- Single-result assertions produce a safety obligation; comma-ok assertions return the target zero value on failure. Nil comparisons are supported.

## Verdicts

| Verdict | Meaning |
| --- | --- |
| `unsat` | No counterexample exists in the modeled execution. |
| `sat` | A counterexample exists. |
| `vacuous` | The premises are unsatisfiable. |
| `error` | Verification failed. |
| `unknown` / `timeout` | No conclusive verdict. |

A spec passes when its verdict matches `expect`. Only `unsat`, `sat`, `vacuous`, and `error` are accepted expectations; `error` matches VC or encoding build failures only. Unknown and timeout always fail. The premises check shares the spec timeout.

Counterexamples report failed obligations, source/spec locations, and relevant model values. Failed witness extraction produces `error` instead of `sat`.

Results involving abstract call boundaries or restricted interface candidates are reported as conditional, with their assumptions listed. They are not unconditional proofs of the original Go program.

## Limitations

Global storage and execution of package initialization functions are unsupported. The frontend requires Go export data via `go list -mod=readonly -export`; use the target module's Go toolchain on PATH. Cached dependencies and local module replacements work offline.
