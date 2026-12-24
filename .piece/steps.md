Test of the runner; never filed.
1. The examples before the theorem are part of the test: do not change or delete them.
2. Find a sum of squares. Search Mathlib for each square used and try at least three forms in scratch files.

ask linear_order file: this is the `variable` line of the ninety examples, which are part of the test and must not change; the theorem does not use it
ask linear_order TauCeti.mul_mul_mul_add_add_le: the proof uses `two_mul_le_add_sq`, which Mathlib states for `[LinearOrder R]` (its proof takes `min` and `max`); with a partial order the statement is false (`ℂ`, `x = exp (π * I / 4)`, `y = z = 0`)
ask near mul_mul_add_add_le: it bounds `C * (p * (h + p + q))` for reals with `p ^ 2 + q ^ 2 ≤ 2` and `1 ≤ r`, by terms in `C`, `r` and `h`; it has no fourth powers of three free variables and holds only over `ℝ`
