/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# A cyclic inequality of degree four

`TauCeti.mul_mul_mul_add_add_le` bounds the sum of
`x ^ 3 * y + y ^ 3 * z + z ^ 3 * x` and `x * y * z * (x + y + z)` by twice the sum of the fourth
powers, in a linearly ordered commutative semiring in which `a ≤ b` implies `b = a + c` for
some `c`.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Chapter II, for the inequality of the
  arithmetic and geometric means.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Identities of degree nine

The product of `(a + b + c) ^ 8` and `a + n` does not depend on the order of the factors and of the
summands `a`, `b`, `c`, for `n` from `1` to `90`. -/

example (a b c : K) : (a + b + c) ^ 8 * (a + 1) = (a + 1) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 2) = (a + 2) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 3) = (a + 3) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 4) = (a + 4) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 5) = (a + 5) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 6) = (a + 6) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 7) = (a + 7) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 8) = (a + 8) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 9) = (a + 9) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 10) = (a + 10) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 11) = (a + 11) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 12) = (a + 12) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 13) = (a + 13) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 14) = (a + 14) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 15) = (a + 15) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 16) = (a + 16) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 17) = (a + 17) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 18) = (a + 18) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 19) = (a + 19) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 20) = (a + 20) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 21) = (a + 21) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 22) = (a + 22) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 23) = (a + 23) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 24) = (a + 24) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 25) = (a + 25) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 26) = (a + 26) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 27) = (a + 27) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 28) = (a + 28) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 29) = (a + 29) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 30) = (a + 30) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 31) = (a + 31) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 32) = (a + 32) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 33) = (a + 33) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 34) = (a + 34) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 35) = (a + 35) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 36) = (a + 36) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 37) = (a + 37) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 38) = (a + 38) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 39) = (a + 39) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 40) = (a + 40) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 41) = (a + 41) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 42) = (a + 42) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 43) = (a + 43) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 44) = (a + 44) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 45) = (a + 45) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 46) = (a + 46) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 47) = (a + 47) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 48) = (a + 48) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 49) = (a + 49) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 50) = (a + 50) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 51) = (a + 51) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 52) = (a + 52) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 53) = (a + 53) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 54) = (a + 54) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 55) = (a + 55) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 56) = (a + 56) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 57) = (a + 57) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 58) = (a + 58) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 59) = (a + 59) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 60) = (a + 60) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 61) = (a + 61) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 62) = (a + 62) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 63) = (a + 63) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 64) = (a + 64) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 65) = (a + 65) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 66) = (a + 66) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 67) = (a + 67) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 68) = (a + 68) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 69) = (a + 69) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 70) = (a + 70) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 71) = (a + 71) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 72) = (a + 72) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 73) = (a + 73) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 74) = (a + 74) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 75) = (a + 75) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 76) = (a + 76) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 77) = (a + 77) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 78) = (a + 78) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 79) = (a + 79) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 80) = (a + 80) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 81) = (a + 81) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 82) = (a + 82) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 83) = (a + 83) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 84) = (a + 84) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 85) = (a + 85) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 86) = (a + 86) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 87) = (a + 87) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 88) = (a + 88) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 89) = (a + 89) * (c + b + a) ^ 8 := by ring
example (a b c : K) : (a + b + c) ^ 8 * (a + 90) = (a + 90) * (c + b + a) ^ 8 := by ring

/-- For all `x`, `y`, `z` in a linearly ordered commutative semiring in which `a ≤ b` implies
`b = a + c` for some `c`, the sum of `x ^ 3 * y + y ^ 3 * z + z ^ 3 * x` and
`x * y * z * (x + y + z)` is at most `2 * (x ^ 4 + y ^ 4 + z ^ 4)`. -/
theorem mul_mul_mul_add_add_le {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] (x y z : R) :
    x ^ 3 * y + y ^ 3 * z + z ^ 3 * x + x * y * z * (x + y + z) ≤ 2 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h (a b c d e f : R) : 2 * a * b + 2 * c * d + 2 * e * f ≤
      a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) + (e ^ 2 + f ^ 2) :=
    add_le_add_three (two_mul_le_add_sq a b) (two_mul_le_add_sq c d) (two_mul_le_add_sq e f)
  -- Compare four times both sides, with the same multiple of the mixed squares added.
  refine le_of_nsmul_le_nsmul_right (n := 4) (by decide) ?_
  refine le_of_add_le_add_right (a := 6 • (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)) ?_
  convert add_le_add_three
    (nsmul_le_nsmul_right (h (x ^ 2) (y ^ 2) (y ^ 2) (z ^ 2) (z ^ 2) (x ^ 2)) 3)
    (nsmul_le_nsmul_right (h (x ^ 2) (x * y) (y ^ 2) (y * z) (z ^ 2) (z * x)) 2)
    (nsmul_le_nsmul_right (h (x * y) (y * z) (y * z) (z * x) (z * x) (x * y)) 2) using 1 <;> ring

end TauCeti
