# tminus

A state that can exist but can never be reached.

## Verification specs

Each entry in `specs` has ordered `steps` and SMT-LIB `postconditions`.
`outcome` defaults to `"returns"`. With safety checking enabled, a reachable
explicit panic then produces a counterexample. `"any"` checks postconditions
on both return and explicit panic. `"panics"` also requires the Boolean
`post_panicked`. Other traps, including bounds and division by zero, keep
their usual safety obligations.
The lowerer evaluates the panic argument in Go evaluation order before emitting the explicit panic.
Writes in the argument take effect, and traps in it carry the usual safety obligations.

A panic preserves earlier writes and skips subsequent steps. A call that
panics and calls skipped afterwards bind their results to their Go zero
values. Earlier completed calls keep their results. A snapshot after a
skipped step sees the state at the panic.

- `"observe": ["m.Inner.X", "m.Bytes[1]", "m.Next"]` captures explicit
  field paths rooted at declarations. Array indices must be in-range integer
  constants. Field names keep their dots, and an index becomes a dot followed
  by its decimal value, as in `post_m.Bytes.1`.
- `"snapshot": "linked"` on a step captures the same declarations and paths
  as `pre` and `post`, immediately after the step. For example,
  `(= linked_m.Next post_m.Next)` compares two pointer object IDs (SMT Int,
  with zero for nil). Labels must be unique. Scalars bind directly and arrays
  support SMT `select`. Whole struct snapshots compare by value. They encode
  leaves in declaration and array-index order as an SMT integer array
  (Booleans use 0 and 1). Use field paths to refer to individual fields.
- A pointer declaration allocates a fresh object. Struct declarations and
  allocated structs have symbolic scalar and array fields and initially nil
  pointer fields. Observation through nil reads the pointee's zero value.
- `{"set_field":"m.Inner.X","field_value":"3"}` writes a nested field.
  The value can be a declared variable of matching type or an in-range
  decimal integer. Writing through nil creates a safety obligation.

### String values

A decl such as `{"name":"path","type":"string"}` introduces a symbolic Go
string. Named string types use the same uninterpreted SMT sort, `Str`.
Go code can compare strings with `==` and `!=`. Symbolic strings can also
take values outside the set of literals mentioned in the query.

In preconditions and postconditions, write `(= pre_path "home")` or
`(distinct post_entry.Name "")`. Double an embedded quote as in
`"a""b"`. The literal denotes the UTF-8 bytes of the text after JSON
decoding. Backslashes are ordinary bytes at the SMT layer. In the JSON
file, for example, write `"preconditions": ["(= pre_path \"home\")"]`.
Go and spec literals with identical bytes share a value. Distinct byte
sequences denote distinct values. The empty literal is the Go zero value.

The lowerer resolves each user contract key to its Go declaration. In the IR,
`contract_targets` stores the suite's distinct display keys in lexical order.
A local function's optional `contract` indexes that table. Imported calls
and interface summaries carry the index on the callee. Each spec's
`contracts` maps those indices to its own predicates.

The runner requires version 4 of the lowered IR. Regenerate previously saved
programs from their original suite specs with `tminus-lower -spec suite.spec.json > program.json`.
Older IR can omit the evaluation of panic arguments.

A raw predicate carries its SMT text and
bindings. Each binding records whether the predicate references its symbol.
The roles `pre`, `post`, `snapshot`, `pre_observe`, and `observe` identify
values for counterexamples. The `literal` role identifies an encoded string constant.
Contract predicates carry their text and tokenized symbols for resolving
arguments and results at each call. Quoted SMT symbols count as one name,
including any spaces or quotes inside them.

A harness assignment with `decl_init: true` initializes a declaration's
local. Execution records the initial model value at that assignment. The
spec field on the assignment supplies its diagnostic location.

Step arguments and `field_value` also accept double-quoted Go string
literals, including Go byte escapes. Use `observe` to bind an individual
string field. Whole-struct SMT snapshots use integer arrays and cannot
represent string fields. String length, ordering, concatenation, indexing,
slicing and range iteration are unsupported.

### Call boundaries

The frontend type-checks the target package with Go export data from
`go list -mod=readonly -export`, run in the target directory. Local module
replacements and dependencies already in the module cache work offline. Run
the lowerer with the Go toolchain used by the target module on PATH.

Each spec can define its own call boundaries. For example, this entry uses
the local module in `testdata/boundaries`:

```json
{
  "id": "Identity_boundaries",
  "opaque": ["Hidden"],
  "contracts": {
    "Hidden": ["(= result0 arg0)"],
    "example.org/dep.Identity": ["(= result0 arg0)"]
  },
  "recursion_depth": 2,
  "steps": [
    {"call": "Wrapper", "args": ["7"], "returns": ["a"]},
    {"call": "External", "args": ["7"], "returns": ["b"]}
  ],
  "postconditions": ["(= post_a post_b)"]
}
```

- `opaque` lists package functions as `F` and methods as `T.M` using the
  declaring receiver type. The lowerer selects a body only when some spec
  reaches it concretely. Calls into imported packages are extern calls,
  except for intrinsics with existing models such as supported `math/bits`
  operations.
- An abstract call assumes normal return and an unchanged heap, including
  objects reachable through pointer arguments. In the default mode each result gets a fresh
  choice at every invocation. Integers respect their Go range. Booleans,
  scalar-element arrays and projected structs use the existing choice model.
  Symbolic pointer results and slice headers require heap models beyond this
  boundary and produce an unsupported-feature error when needed.
- `"opaque_function": ["Hidden", "Cell.Read"]` selects deterministic, read-only
  abstractions per declaring function or method. Use this for calls whose only
  inputs are their arguments (including the receiver) and reachable memory.
  Inputs include scalar values, array elements, all struct fields, and pointer
  identities together with their pointee snapshots at the call. Changes to a
  separate object therefore leave the application unchanged. This mode requires
  a finite input layout with integer, Boolean or string scalar leaves. Recursive
  types, interfaces, slices and function inputs are rejected. Use `opaque` for fresh results, including calls that depend on
  unmodeled state. A target can occur in only one mode.
- `contracts` maps a callee name to a list of Boolean SMT-LIB expressions.
  Imported functions use their full import path followed by `.F`. Imported
  methods use Go's full method name, e.g. `(*example.org/dep.T).M`.
  A contract applies each time that target is abstracted, including at a
  recursion cutoff. Its expressions are assumed on the calling path.
  For `opaque_function`, they constrain applications of the same function
  at reached inputs. A contract with no applied predicate fails the spec.
  `arg0`, `arg1`, … and `result0`, `result1`, … are local to that call.
  For methods the receiver is `arg0`. Values have the same SMT representation
  as harness bindings. An omitted contract leaves the results unconstrained
  within their types.
- `expect` accepts `unsat` (the default), `sat`, `error`, or `vacuous`.
  A spec passes when its reported verdict matches `expect`. `error` matches
  only a build failure (`error.stage` of `vc` or `encode`, such as an
  unsupported feature), never a solver or witness failure. A timeout or
  unknown verdict always fails.
- On `sat`, each obligation that fails in the returned model carries its
  location and the relevant input, snapshot and abstract call values. The CLI
  prints `name = value`; JSON places the same SMT values (strings) in the
  obligation's `model` object. Repeated executions of a call site are numbered.
  JSON records spec locations such as `Quotient_d3_is_5:postconditions[0]` in
  the obligation's `spec` field and Go locations in `path`, `line` and `col`.
  If witness extraction fails, the verdict is `error`. The JSON row carries
  `error.stage = "witness"` and `error.message`, and standard error prints
  the spec ID, stage and reason.
  Model objects and failed-obligation lines require successful extraction.
  `unknown` and `timeout` report model availability from the verdict.
- When the solver answers `unsat` for a spec with assumptions, the runner also
  checks the premises alone. If they are unsatisfiable the verdict is
  `vacuous` in the CLI and JSON. The CLI adds `premises unsatisfiable` under
  the row. Both checks share the spec's timeout. If the premises check returns
  `timeout` or `unknown`, the runner reports that verdict.
- `recursion_depth` is the number of additional active invocations allowed
  per function on one call path. The default is 2. Zero executes the initial
  invocation and abstracts the first re-entry. This also bounds mutual
  recursion. The executor retains its inlining limit for distinct functions.
  Deep recursive paths use additional native stack segments as needed.
- Selection retains fields accessed by source expressions, promoted receivers,
  `observe` and `set_field`. Whole-struct SMT bindings require all their value
  fields. The IR stores the selected fields in source order and remaps field
  indexes. Selection follows relevant global initializers and package init
  functions that reference the selected globals through static calls. Global
  storage and executing package init functions remain unsupported.

The runner prints `{verdict} under assumptions` when symbolic execution used
a call boundary. JSON sets `conditional` to true whenever the assumptions
array is nonempty. The `assumptions` array identifies each boundary or
contract by `kind`, `target` and `location`, with the SMT
`predicate` for contracts. Locations refer to the source call or harness
step. This records sites used to build the query, including guarded branches.

### Interface inputs and dispatch

Declare an interface input by its Go type, for example
`"decls": [{"name":"x","type":"Node"}]`. Its dynamic type and payload are
symbolic. Tag zero is the nil interface. A boxed nil pointer has its pointer
type's tag. A single-result assertion emits a `type_assert` safety obligation.
The comma-ok form returns the target type's zero value on failure.

A suite can set `"implementors": {"Node":["Low","High","*Leaf"]}`.
The keys and elements use Go type syntax in package scope. Each element must
be a distinct concrete implementation according to Go's method set. The
list applies to the entire suite, including interface fields, function
arguments and results. Without an entry, selection takes concrete named
type declarations reached by the suite, checks both the value and pointer
method sets, and sorts the matches by qualified Go type spelling. Empty
interfaces also include the supported basic types used in selected declarations. Dispatch
also selects the called concrete methods and their dependencies.

For a closed interface, both `sat` and `unsat` over a symbolic interface input
or an interface-typed assertion are reported as conditional on the listed candidates.
The assumption lists the candidate types in order and uses the kind
`implementors` for a suite entry or `inferred_implementors` for an inferred list.

For one through eight candidates, calls dispatch to the matching method.
The limit bounds the number of alternative method bodies per call site.
Use `"observe":["r.Value"]` to bind an interface field directly. For example,
with `"Node":["Low","High"]`, `(= pre_r.Value 2)` selects High. Inputs and
returns use the same one-based numbering in `pre_x` and `post_result`.
Explicit lists use their written order. Snapshots preserve the tag at that
step. The model supports interface comparisons with nil.

An empty list, no inferred matches, or more than eight candidates opens
the interface to a summary. In the IR, `open` marks a summary world and
`implementors` lists its known concrete tags. A closed interface uses the
same list as its complete set. The IR records the total Go method count and
the selected methods. Each entry carries its index in the complete Go interface
method set. The `method` on a call refers to that index. When the bound is exceeded,
the summary assumption includes `implementor_limit`. An open interface tag is an opaque nonnegative
integer, with zero still denoting nil. Each executed summary method call
uses the opaque-call heap and fresh-result semantics. Its report includes
`conditional: true` and an `interface_summary` assumption with the qualified
method name and source location. For example, `"contracts":{"Unknown.Fetch":
["(= result0 8)"]}` constrains that summary result. Closed dispatch respects
the concrete method's own opaque setting, contracts and recursion depth.
