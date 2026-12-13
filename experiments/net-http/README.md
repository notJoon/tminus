# Go net/http response status rules

This [suite](status.spec.json) checks two functions in the unmodified Go 1.27.0
`net/http` package. Each proof ranges over every value of a Go `int` on the
tested darwin/arm64 target. Safety checks were enabled, all 66 postconditions
were included, and the verifier reported no abstract call assumptions.

| Claim | Result |
| --- | --- |
| `bodyAllowedForStatus` returns false exactly for 100–199, 204 and 304 | unsat |
| `StatusText` returns the expected phrase for each of 62 named codes | unsat |
| `StatusText` is nonempty exactly for those 62 codes | unsat |
| A 304 passes the body-allowed check | sat, code 304 returns false |
| Every code from 200 through 299 has a nonempty phrase | sat, code 209 returns the empty string |

The phrase table is a regression snapshot taken from native Go 1.27.0 by
enumerating codes 0–999. The symbolic domain check also covers negative and
arbitrarily large representable codes. Native Go reproduced both controls,
and a native check of the body helper matched the spec for −1 through 1000
and both integer limits. The body rule depends only on the status code. Request
method handling, response writing, network I/O and concurrency fall outside
this suite.

## Reproduction

Run from the repository root with Go 1.27.0 and Z3 5.1.0.

```sh
go run ./cmd/tminus-lower -spec experiments/net-http/status.spec.json > /tmp/http-status.ir.json
cargo build --locked --release --bin tminus-verify
"${CARGO_TARGET_DIR:-target}/release/tminus-verify" --timeout 10 \
  --json /tmp/http-status.report.json /tmp/http-status.ir.json
```

On baseline `150aa3f`, loading the full package failed while resolving
`httpguts` offline. Loading only `status.go` produced IR deeper than the JSON
reader could parse. On this branch the standard library loader uses the Go
distribution's vendored dependencies, and the lowerer emits sequential tests
for switch cases consisting of a single return. The JSON reader retains its
depth limit.
