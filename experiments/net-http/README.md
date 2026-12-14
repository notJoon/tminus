# Write your first spec

In this tutorial, you'll write a spec, verify a property against real Go code, and inspect a counterexample.

You'll use `bodyAllowedForStatus`, an unexported function in Go's `net/http` package, to verify a simple HTTP rule: a 304 response must not contain a body.

## Prerequisites

- Go
- mise
- Z3

From the repository root, install `tminus`:

```sh
mise run install
```

Make sure Cargo's bin directory (`~/.cargo/bin` by default) is on your `PATH`.

This tutorial was tested with Go 1.27.0 and Z3 5.1.0.

## 1. Write a spec

Create a file named `first.spec.json` with two cases:

- `NoBody304`: Verify that a 304 response does not allow a body.
- `AllowBody304`: Deliberately assert the opposite to obtain a counterexample.

```json
{
  "package_dir": "${GOROOT}/src/net/http",
  "specs": [{
    "decls": [{"name": "code", "type": "int"}],
    "steps": [{"call": "bodyAllowedForStatus", "args": ["code"], "returns": ["ok"]}],
    "cases": [
      {
        "id": "NoBody304",
        "preconditions": ["(= pre_code 304)"],
        "postconditions": ["(not post_ok)"]
      },
      {
        "id": "AllowBody304",
        "preconditions": ["(= pre_code 304)"],
        "postconditions": ["post_ok"],
        "expect": "sat"
      }
    ]
  }]
}
```

The spec has three main parts:

- `decls` declares a symbolic Go `int` named `code`.
- `steps` calls the function with `code` and binds its return value to `ok`.
- `cases` defines the conditions to verify.

Each case uses `pre_code` to refer to the input before the call and `post_ok` to refer to the return value after the call.

## 2. Run the spec

```sh
tminus first.spec.json
```

You should see output similar to the following (elapsed times may vary):

```text
| spec | expect | verdict | result | ms |
| --- | --- | --- | --- | ---: |
| NoBody304 | unsat | unsat | pass | 20 |
| AllowBody304 | sat | sat | pass | 1 |

**AllowBody304**

failed postcondition: post_ok (postconditions[0])

    pre_code = 304
    post_ok = false

2 pass, 0 fail, 0 timeout, 0 error
```

## 3. Understand the results

`tminus` asks the solver whether an execution exists that violates the specified conditions.

| Verdict | Meaning |
| --- | --- |
| `unsat` | No counterexample exists. |
| `sat` | A counterexample exists. |

`NoBody304` returns `unsat`: the solver finds no execution in which a 304 response allows a body.

`AllowBody304` returns `sat` and produces a counterexample:

- `pre_code = 304`
- `post_ok = false`

The counterexample shows that the function returns `false`, violating the specified postcondition.

Both cases pass because their verdicts match their expectations. The default expectation is `unsat`, while `AllowBody304` explicitly expects `sat`.

## 4. Make the spec fail

In `AllowBody304`, change the expectation to:

```json
"expect": "unsat"
```

Run the spec again:

```sh
tminus first.spec.json
```

`AllowBody304` now fails because the solver finds a counterexample when none was expected.

## Next steps

So far, you've verified a property for a single input. The [full example](status.spec.json) extends this to verify:

- The body allowance rule across the entire Go `int` domain.
- The status text returned by `StatusText` for 62 named status codes.
- Counterexamples to deliberately incorrect properties.

Run the full example from the repository root:

```sh
tminus experiments/net-http/status.spec.json
```
