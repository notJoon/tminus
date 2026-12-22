# Spec file reference

A **Suite** describes one Go package. A **Case** specifies the inputs, actions, and checks for one verdict. A **Step** is one call or assignment in a Case. A **Group** shares declarations and Steps among Cases. For a walkthrough, see [Write your first spec](https://github.com/notJoon/tminus/blob/main/experiments/net-http/README.md). For the interpretation of a verdict, see [How tminus works](HOW_IT_WORKS.md). For Go harnesses and scans, see the [Go harness and scan reference](GO_REFERENCE.md) and the [command-line reference](CLI.md).

## Suite layout

A `*.spec.json` file contains one JSON object. Unknown fields, incompatible JSON types, and trailing JSON content are errors. The Default column shows JSON literals. A dash (—) marks a field with no general default. The description states when it is required.

This complete Suite assumes the file is in the repository root.

```json
{
  "package_dir": "testdata/quotient",
  "specs": [{
    "id": "Quotient_d3_is_4",
    "decls": [{"name": "d", "type": "int"}],
    "preconditions": ["(= pre_d 3)"],
    "steps": [{"call": "Quotient", "args": ["d"], "returns": ["r"]}],
    "postconditions": ["(= post_r 4)"]
  }]
}
```

### Suite fields

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `package_dir` | string | — | Required. Nonempty package path. Relative paths resolve from the Suite file. See [Package loading](#package-loading) for supported roots. |
| `specs` | array of Cases or Groups | — | Required. Must expand to at least one Case. |
| `suite_name` | string | `""` | Descriptive label. |
| `files` | array of strings | `[]` | An omitted or empty list enables discovery. Explicit paths select source files from the package. |
| `smt_defs` | array of strings | `[]` | Each entry is one SMT-LIB `define-fun` or `define-sort`. Suite definitions precede Case definitions. |
| `implementors` | map of strings to string arrays | `{}` | Maps interface names to concrete types. An absent key enables inference for that interface. See [Interfaces](#interfaces). |

### Grouped cases

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `decls` | array of declarations | `[]` | Shared inputs for every child Case. |
| `steps` | array of Steps | `[]` | Shared execution sequence for every child Case. |
| `cases` | array of Cases | — | Required. A nonempty array identifies a Group. Each child supplies its own Case fields and inherits both shared fields. |

A Group accepts only these three fields. A child that specifies `decls` or `steps` is rejected, even if the value is empty or null. This Group is one entry in `specs` for the quotient package.

```json
{
  "steps": [{"call": "Quotient", "args": ["3"], "returns": ["r"]}],
  "cases": [
    {"id": "Four", "postconditions": ["(= post_r 4)"]},
    {"id": "Five", "postconditions": ["(= post_r 5)"], "expect": "sat"}
  ]
}
```

## Case fields

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `id` | string | — | Required. Nonblank identifier, unique across the Cases in a CLI invocation. |
| `description` | string | `""` | Optional description of the property. |
| `decls` | array of declarations | `[]` | Symbolic inputs, defined below. |
| `preconditions` | array of strings | `[]` | Boolean predicates assumed before the first Step. |
| `steps` | array of Steps | `[]` | Calls and assignments in array order. |
| `observe` | array of strings | `[]` | Additional paths exposed to predicates. See [Observed values](#observed-values). |
| `postconditions` | array of strings | — | Required except when `outcome` is `"panics"`, which permits an omitted or empty list. Each entry is a Boolean predicate. |
| `outcome` | string | `"returns"` | Accepts `returns`, `any`, or `panics`. An empty string selects the default. See [Outcomes](#outcomes). |
| `expect` | string | `"unsat"` | Expected verdict, after trimming whitespace and converting to lowercase. A blank selects the default. See [Expected verdicts](#expected-verdicts). |
| `check_safety` | Boolean | `true` | Includes runtime trap checks. With `false`, postconditions, model bounds and unsupported-site reachability are still checked. |
| `skip_init` | Boolean | `false` | Skips package init functions. Package-variable support is separately limited. See [Go frontend](#go-frontend). |
| `opaque` | array of strings | `[]` | Local targets whose bodies are replaced with fresh results. |
| `opaque_function` | array of strings | `[]` | Local targets modeled as deterministic, read-only functions. |
| `contracts` | map of strings to string arrays | `{}` | Maps an abstract call target to Boolean predicates. See [Contracts](#contracts). |
| `smt_defs` | array of strings | `[]` | Additional definitions in the same format as Suite definitions. |

### Declarations

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `name` | string | — | Required. A unique predicate identifier within the Case. The name `_` is reserved. |
| `type` | string | — | Required. A supported Go type expression resolvable in the package, such as `int`, `[2]byte`, or `*Inner`. |

Qualified types use source import names, including explicit aliases. A qualifier must identify one package across the selected files. Imported types must be exported and generic types must be instantiated.

### Verification bounds

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `max_loop_unroll` | integer | `34` | Maximum body iterations per loop execution. Zero selects the default. Positive bounds must fit the IR’s unsigned 32-bit loop fuel. |
| `recursion_depth` | integer | `2` | Nonnegative number of additional active invocations per function before abstraction. Zero permits the initial call. See [Abstraction rules](#abstraction-rules). |

At the loop bound, tminus checks the condition once more on each still-active path. A path that needs another iteration violates a `loop_exhaustion` obligation. A path that exits exactly at the bound satisfies it. This obligation is included even with `check_safety: false`.

Recursion is counted separately for each function on the active call stack. With depth 2, the initial invocation and two recursive invocations can execute their bodies. The next active invocation is abstracted. A completed call releases its slot. The report lists the cutoff as an assumption.

## Steps

A Step contains one call or one field assignment. Either form may carry a snapshot label.

### Function calls

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `call` | string | — | Required for calls. Local function name `F` or method name `T.M`, where `T` declares the method. |
| `args` | array of strings | `[]` | One operand per non-receiver parameter, in signature order. |

### Method calls

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `receiver` | string | — | Required for methods. Names a declaration of the exact receiver type. Plain function calls omit it. |

With `i` declared as `*Inner` in the structs package, this Step calls its pointer-receiver method.

```json
{"call": "Inner.Set", "receiver": "i", "args": ["7"]}
```

### Field assignments

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `set_field` | string | — | Required for assignments. A writable path rooted at a declaration, using field selectors or constant array indices. |
| `field_value` | string | — | Required for assignments. An operand assignable to the target, e.g. `"3"` for an integer field. |

An assignment excludes call operands. Writing through nil raises a nil-dereference safety obligation.

### Return bindings

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `returns` | array of strings | `[]` | Empty discards all results. A nonempty list requires one entry per result. An empty name or `_` discards that position. Other names must be unique return bindings. |

A binding named `r` exposes the call result as `post_r` in postconditions. Return bindings do not declare variables for later call operands, receivers, observation paths, or labeled snapshots.

### Snapshots

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `snapshot` | string | `""` | Captures declarations and observed paths immediately after the Step. A nonempty label must be a unique identifier in the Case. Labels `pre` and `post` are reserved. |

```json
{"set_field": "i.X", "field_value": "3", "snapshot": "saved"}
```

With `i.X` in `observe`, a postcondition can refer to `saved_i.X` even after a later Step overwrites the field.

### Operands

Call arguments and assignment values are JSON strings containing a declaration name or a supported literal. Decimal integer literals must fit the destination type. String operands use double-quoted Go syntax inside JSON, e.g. `"args":["\"ready\""]`. The literal `nil` is supported for interface and external types. General SMT-LIB expressions belong in predicates.

## Predicates

Preconditions, postconditions, and contracts contain Boolean SMT-LIB expressions. Each precondition is assumed and each postcondition is checked separately. SMT-LIB is the predicate language for all frontends. This keeps existing suites compatible and gives each predicate the same arithmetic and comparison rules regardless of the source language. The frontend interprets source-specific type names, calls, and observed paths.

### Names

Declaration names, return names, and snapshot labels accept ASCII letters, digits, and the punctuation `~!@$%^&*_-+=<>.?/`. An identifier cannot start with a digit. Generated state names must be unambiguous. Prefixes such as `saved_`, `written_`, and `linked_` come from the Step’s chosen snapshot label.

| Symbol | Available in | Meaning |
| --- | --- | --- |
| `pre_d` | Preconditions and postconditions | Initial value of declaration `d`. |
| `post_d` | Postconditions | Final value of declaration `d`. |
| `post_r` | Postconditions | Named result of a call. |
| `saved_d` | Postconditions | Value of declaration `d` immediately after the Step labeled `saved`. |
| `post_panicked` | Postconditions | Whether the execution reached an explicit panic. |
| `arg0`, `result0` | Contracts | Arguments and results of an abstract call, numbered from zero. A method’s receiver occupies `arg0`. |

### Observed values

The `observe` array contains paths rooted at declarations. A path must include at least one field selector or array index. Selectors name fields directly at each level. Indices must be in-range Go integer constants. Pointer dereferences along the path are implicit. Supported endpoints are integer, Boolean, string, external, pointer, array, slice, and interface values.

For a declaration `i` of type `*Inner`, these Case fields compare an observed array element before and after the Steps.

```json
{
  "observe": ["i.Bytes[1]"],
  "postconditions": ["(= pre_i.Bytes.1 post_i.Bytes.1)"]
}
```

Predicate names retain the field path and encode each index as a dot followed by its decimal value. A labeled snapshot uses the same suffix, e.g. `saved_i.Bytes.1`. Reading through nil for observation yields the pointee’s zero value.

### Value representation

**Integers and Booleans.** Integer bindings use mathematical integers constrained by the Go type. For width *w*, the unsigned range is 0 through 2ʷ − 1 and the signed range is −2ʷ⁻¹ through 2ʷ⁻¹ − 1. Go integer arithmetic wraps to the result width on overflow. The Go frontend uses gc/amd64 sizes, including 64-bit `int`, `uint`, and `uintptr`. Arithmetic written directly in an SMT-LIB integer predicate uses unbounded integers. Boolean bindings use `true` and `false`.

**Strings.** Equality and inequality compare bytes. Go `len(s)` counts bytes and is zero exactly when `s == ""`. A symbolic string can differ from every literal in the Case. An SMT-LIB string literal escapes an embedded double quote by doubling it. JSON escaping also applies.

Adding an empty string preserves the other operand. Queries with symbolic concatenation use SMT sequences of 8-bit values, so concatenation, equality and length preserve Go bytes, including invalid UTF-8. The executor folds literal pairs up to 4,096 result bytes. Larger literal pairs and further additions to those abstract results use the uninterpreted function `$str_concat` to bound repeated doubling. These cases are conditional and native playback skips them.

**Arrays.** A predicate reads an element with `select`, e.g. `(select pre_a 1)`. For a pointer to an array, the compatibility bindings `pre_a_ptr`, `pre_a_elems_arr`, and `pre_a_elems_len` expose its identity, contents, and fixed length. The same suffixes apply to later snapshots.

**Slices.** Slices with scalar elements support symbolic lengths and capacities. A two-index reslice checks an explicit upper bound against capacity and defaults to the current length when omitted. In a predicate, `(select post_s 0)` reads the first element of the captured window. Go harness and scan inputs can share a backing allocation when their Go element types match. Each non-nil window must fit its selected allocation, including its capacity. Whole package arrays, slice backings and the pointee of a package pointer participate in input aliasing. Unsupported overlaps through aggregate fields are rejected. A named return captures the elements when the call returns. An observed field captures them at the corresponding snapshot. Indices outside the window yield the element type’s zero value. The predicate binding represents contents only, so nil and empty slices have the same binding.

**Pointers.** A pointer binds to an integer object ID. Zero denotes nil, and equal nonzero IDs denote aliases. For zero-size pointees, Go code can compare a pointer with nil; comparing two non-nil zero-size pointers is rejected because Go leaves their runtime addresses unspecified. Raw SMT predicates, call contracts, and whole-struct snapshots cannot observe a zero-size pointer’s object ID. Each top-level pointer declaration allocates a distinct non-nil object with a symbolic pointee. Passing the same declaration twice passes the same pointer. Assignments can establish aliases later.

**Structs.** In spec declarations, scalar and array fields start symbolic, and pointer fields start nil. In scan and Go harness inputs, a struct field can hold a symbolic pointer to a scalar, scalar array, scalar slice or supported pointer-free struct. It can be nil or select compatible input or package storage. Multiple pointer inputs must target the same scalar type. Inputs with a possible unmodeled storage overlap are rejected. When such an input holds a pointer field, a `sat` or `unsat` verdict that depends on its unexported fields, or on a pointee with unexported fields, is conditional on that state being reachable through the public API and lists a `public_api_reachability` assumption. Whole-struct snapshots compare by value as integer arrays in field declaration and array-index order. Boolean leaves encode as 0 or 1. Structs with string fields or pointers to zero-size types require individual field observation.

## Outcomes

| `outcome` | Paths checked by postconditions | Explicit panic |
| --- | --- | --- |
| `returns` | Normal returns | Violates a safety check when safety checking is enabled. |
| `any` | Normal returns and explicit panics | Panic state is available to postconditions. |
| `panics` | Normal returns and explicit panics | Adds the postcondition `post_panicked`. A normal return violates it. |

With `returns`, if every feasible path panics, no normal-return path can violate a postcondition. Turning off safety checks can therefore yield `unsat` even for a false postcondition. The separate verdict `vacuous` refers to unsatisfiable premises.

Panic arguments are evaluated in Go order. An explicit panic preserves completed writes and earlier call results. Registered deferred calls run in reverse order during unwinding, including when a callee or a deferred call panics. Subsequent Steps are skipped, results of the panicking and skipped calls are zeroed, and later snapshots see the panic state. Other runtime traps, including division by zero, retain their own safety obligations when safety checks are enabled.

## Call boundaries

### Abstraction rules

Imported calls other than modeled intrinsics (`math/bits` operations and nilness-only `errors.New` / `fmt.Errorf`), explicitly opaque calls, open interface dispatch, and recursive calls beyond the [configured depth](#verification-bounds) are abstracted. `errors.New` and `fmt.Errorf` evaluate their arguments and return a non-nil opaque error without closing an inferred `error` interface; calling `Error()` on an interface that may hold an opaque error, or asserting an `Unwrap()` interface when `fmt.Errorf` may wrap (`%w`), is rejected. Each abstract call assumes normal return and an unchanged heap, including memory reachable through arguments. Symbolic pointer results and slice headers are unsupported at these boundaries.

### Opaque calls

The `opaque` list names local functions or methods whose calls produce fresh, type-constrained results. Two calls with identical inputs may return different values. Local targets use `F` or `T.M`.

### Deterministic opaque calls

A target in `opaque_function` produces the same results for the same arguments, receiver, pointer identities, and reachable memory. This requires a finite input layout with integer, Boolean, or string leaves. Recursive types, interfaces, slices, and function inputs are unsupported. Listing a target in both opaque modes is an error.

### Contracts

Each contract constrains results whenever its target is abstracted, including at a recursion cutoff. Argument and result bindings are listed under [Names](#names). Imported targets use fully qualified names such as `example.org/dep.F` or `(*example.org/dep.T).M`.

For example, `"contracts":{"example.org/dep.Identity":["(= result0 arg0)"]}` assumes the result equals its argument. Omitting a contract permits any result consistent with the call mode and type. An unused contract fails the Case.

## Interfaces

An interface declaration has a symbolic dynamic type and payload. For example, `"implementors":{"Score":["Low","High"]}` lists two distinct concrete types implementing `Score`. For keys absent from the map, candidates are inferred from selected declarations. Empty interfaces such as `any` stay open unless explicitly configured.

| Candidate count | Dispatch | Predicate tag |
| --- | --- | --- |
| 1–8 | Uses concrete methods. Symbolic interface inputs and interface-typed assertions make the verdict conditional on the candidate set. | One-based index in explicit list order or inferred qualified-type order. |
| 0 or more than 8 | Uses an open summary with fresh results and an unchanged heap. Method contracts can constrain results. | Opaque nonnegative integer. |

An interface symbol refers directly to the tag. For a declaration `v` of type `Score` in the example, `(= pre_v 2)` selects `High`. Tag zero denotes a nil interface. A boxed nil pointer retains its concrete type tag. Single-result assertions have a safety obligation. A failed comma-ok assertion returns the target type’s zero value and `false`.

## Verdicts

| Verdict | Meaning |
| --- | --- |
| `unsat` | No modeled execution violates an included check. |
| `sat` | A modeled execution violates at least one included check. |
| `vacuous` | The premises are unsatisfiable. |
| `error` | Verification failed. The report identifies the failing stage. |
| `unknown` | The solver could not decide the query. |
| `timeout` | The Case exceeded its wall-clock budget. Discovery, lowering, verification, the premises check and optional playback share that budget. |

An unsupported trap proven reachable produces an `error` at stage `unsupported`, even when another input violates an assertion. This tool limitation always fails the Case.

### Expected verdicts

The row passes when its verdict matches `expect`. Accepted expectations are `unsat`, `sat`, `vacuous`, and `error`. An expected `error` matches only verification-condition generation and encoding errors. Input, solver, and counterexample-extraction errors always fail, as do `unknown` and `timeout`. A conditional verdict lists the assumptions it depends on.

### Counterexample reports

The JSON field `generated_obligation_count` counts obligations after VC generation completes. Zero means the completed VC contains no obligations. A timeout during VC generation leaves the count absent. If the worker reports the count and then times out during encoding or solving, the count remains available even when `obligations` contains no details. A generated obligation can still await a solver result.

Each failing check includes its source or Case location and relevant values. Arrays and slices show up to 32 elements, followed by `...` when truncated. Nil slices show `nil` and empty non-nil slices show `[]`. Non-nil pointers show object IDs, preserving visible aliases. Strings outside the known literals receive distinct representatives of the modeled byte length where possible. Native playback skips symbolic inputs without faithful representatives, including generated strings longer than 4,096 bytes. The JSON row’s `input_order` lists input names in parameter order. Markdown lists inputs in parameter order and omits local values that match their same-named inputs. Go `tm.Assert` failures show `failed assertion at` followed by the source location. An interface with an unobserved payload shows its dynamic type followed by `(…)`, using a short name from the IR type when no label is available. The CLI option `--raw-model` exposes solver values. Failed witness extraction produces `error`.

### Native playback

`tminus test --playback` and `tminus scan --playback` run each `sat` counterexample natively with `go test`, adding generated test files to the package through an overlay. The row's `playback` field reports one status. `reproduced` means the call panicked, `spurious` means it returned normally or panicked in a `tm.Assume` premise other than the failing site, `skipped` gives the reason the model has no faithful Go value, `error` reports a build or execution failure, and `timeout` means the shared budget ran out. Playback never changes a scan verdict, its expectation or the exit status. A harness playback timeout reports the row as `timeout`. The scan summary adds the number of spurious playbacks.

Scan playback rebuilds the inputs of the first failing obligation, in obligation order, whose model has a Go representation. It reads integers, Booleans and strings with concrete bytes. It also reads arrays, structs, pointers and slices, including elements beyond the 32 shown in the report. Pointers that share an object ID share one allocation. Slices that share an allocation become windows `back[off:off+len:off+cap]` of one backing array, so capacity-only elements and nil versus empty slices are preserved. A pointer or slice that selects package storage reuses the package variable. Playback skips the row when an input needs a symbolic string, storage outside the inputs and package variables, more than 65,536 materialized elements, a parameter type the package cannot spell, or an abstract call. Arguments are built before the recovered call, so a failure while building them is an `error`. Packages other than `main` get a same-package bridge and an external test package, which avoids import cycles in packages that `testing` imports. Generated helpers use generics and need Go 1.18 language support in the module.

## Limitations

### Go frontend

Go scans and Go harnesses load same-module dependencies from source, including blank imports. The frontend selects variable initializers in Go package and declaration dependency order. Initialization of the installed standard library is trusted. Non-standard dependencies loaded from export data that may run initialization code contribute a reported assumption of normal return and unchanged modeled state. An unused initializer can be omitted when evaluating it has no visible effects and cannot panic. `skip_init` applies only to package `init()` functions. Selected `init()` functions remain unsupported. The harness starts on normal completion of initialization, including an explicit return. An initialization panic is a separate safety obligation even when the harness expects a panic.

Scans require selected globals to retain their initialized values across calls. They reject mutable or escaping storage. An explicit Go harness or JSON Case can write supported globals. If initialization cannot be lowered, a scan or explicit proof whose target has no dependency on global storage can still be checked under the reported assumption of successful package initialization. Targets depending on global storage report the lowering error. Private read-only constant map literals can be folded. Concrete calls to generic source functions are specialized per instantiation.

String ordering, indexing, slicing, and iteration are unsupported. The frontend rejects opaque panic formatting for aggregates, interfaces, and arguments that may invoke user methods. It rejects evaluation orders it cannot preserve across calls, receivers, and assignments with interfering reads and writes.

### Unsupported constructs

A function body may preserve an unsupported operation as a terminal trap with a source position and reason. Verification checks its reachability under the premises and reported bounds even with `check_safety: false`. The reachability check receives half the remaining solver budget. If it proves a site reachable but cannot extract its witness, the error lists all candidate sites. After an unreachable or inconclusive result, verification checks the ordinary obligations with the remaining budget. An ordinary counterexample yields `sat`. If the ordinary goal is unsatisfiable and reachability was inconclusive, the Case retains the reachability `timeout` or `unknown`.

- Unsupported builtins that reach call lowering report `unsupported builtin <name>` (for example, `append` or `unsafe.Add`). Deferred builtin calls report `unsupported deferred builtin <name>`, as in `defer panic(x)`.
- Other maps report `unsupported Go type map[...]` (unnamed), `unsupported named type <Name>` (local named) or `package variable <name> is not supported yet`. Named map types from other packages are opaque.
- Slice and array elements must have an underlying integer, boolean or string type. Other elements, including structs, interfaces, pointers, nested slices, maps and functions, report `unsupported slice element type` or `unsupported array element type`. Named slice types from other packages with unsupported elements are represented as opaque values. [Issue #8](https://github.com/notJoon/tminus/issues/8)
- Returning an unnamed function type such as `func()` reports `unsupported Go type func(`. Indirect calls report `unsupported call target` or, for a named function type, `call through <type> is unsupported`. Call the function directly when its target is known.
- In a function called by a Go harness, an ordinary call that requires a modeled body produces an `unsupported` error if execution reaches it. Verification continues on paths that skip the call, including short-circuited operands. The harness body, premise predicates and their dependencies still require modeled calls. Deferred external calls are rejected during lowering. An enclosing construct that cannot preserve the evaluation point, such as a loop head requiring a condition value, still fails during lowering. JSON spec cases can abstract it as described in [Call boundaries](#call-boundaries).

## Package loading

Relative `package_dir` paths resolve from the Suite file’s directory. Absolute paths are accepted. A leading `${GOROOT}` resolves through `go env GOROOT`. A `${GNO_DIR}` reference requires a nonempty `GNO_DIR` environment variable.

Without an explicit file list, discovery includes non-test Go files matching the active build constraints and non-test, non-filetest Gno sources. Relative entries in `files` resolve from the package directory.

The frontend reads import data offline with `go list -mod=readonly -export` (`-mod=vendor` for standard-library suites). It sets `GOTOOLCHAIN=local` for this command, so the active Go installation must satisfy the target module’s minimum version and its compiler must match its `go` executable. Dependencies must be cached, available through local module replacements, or supplied by the Go distribution.
