# tminus

A state that can exist but can never be reached.

timus is an SMT-based verification tool. It checks whether a sequence of function call can violate a specified property.


## Features

* Verify postcondition and runtime safety under specified preconditions.
* Explore symbolic inputs and inspect counterexamples.
* Observes state changes across multiple calls.
* Model external calls and interface dispatch with explicit assumptions


## Specification

Verifications specs are written in JSON with SMT-LIB predicates.

See [spec](specification.md) documentation for the format and supported semantics.




