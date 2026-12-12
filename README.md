# tminus

A state that can exist but can never be reached.

## Verification specs

Each entry in `specs` has ordered `steps` and SMT-LIB `postconditions`.
`outcome` defaults to `"returns"`. With safety checking enabled, a reachable
explicit panic then produces a counterexample. `"any"` checks postconditions
on both return and explicit panic. `"panics"` also requires the Boolean
`post_panicked`. Other traps, including bounds and division by zero, keep
their usual safety obligations.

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
