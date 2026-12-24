# Notes

- `mul_mul_mul_add_add_le`: `[Field K]` is weakened to `[CommSemiring R] [ExistsAddOfLE R]`; the
  proof uses no inverse and no subtraction. The conclusion and the name are unchanged.
- The name describes only the last summand on the left, `x * y * z * (x + y + z)`. A rename to
  `pow_three_mul_add_mul_mul_mul_add_add_le` was tried and taken back, because the check then
  reported the agreed statement as missing.
- The docstring and the file header described another statement (only `x * y * z * (x + y + z)`,
  without the factor `2`); they now describe the theorem.
- The `variable` line with `[Field K]` stays, because the ninety examples use it.
- `import Mathlib.Tactic.Ring` is added (the examples need it), `import Mathlib.Tactic.Linarith` is
  removed (nothing uses it).
- Forms tried in `.piece/scratch`: A, `linarith` from nine squares; B, `nlinarith` with the squares
  of `2 * x ^ 2 - x * y - y * z` and its rotations; C, an identity for four times the difference, over an
  `IsOrderedRing` commutative ring; D, nine instances of `two_mul_le_add_sq`. All compile; D is used,
  because it needs no subtraction.
