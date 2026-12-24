Roadmap: none

This adds a cyclic inequality of degree four in three variables, over a linearly ordered commutative semiring:

```lean
theorem mul_mul_mul_add_add_le {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] (x y z : R) :
    x ^ 3 * y + y ^ 3 * z + z ^ 3 * x + x * y * z * (x + y + z) ≤ 2 * (x ^ 4 + y ^ 4 + z ^ 4)
```

The classes cover linearly ordered fields and commutative rings, and also `ℕ` and `ℝ≥0`. The file also has ninety examples, identities of degree nine over a field; the theorem does not use them.

Not included: the case of equality, more than three variables, and separate statements for the two parts of the left side.

Proof. Over a ring, four times the difference of the two sides is the sum of squares `3 * ∑ (x ^ 2 - y ^ 2) ^ 2 + 2 * ∑ (x ^ 2 - x * y) ^ 2 + 2 * ∑ (x * y - y * z) ^ 2`, where each sum runs over the three rotations of `x`, `y`, `z`. Each square is one instance of Mathlib's `two_mul_le_add_sq`, which needs no subtraction. The proof adds these nine instances with the weights `3`, `2`, `2`, cancels `6 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)` and then the factor `4`.

Reference: G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Chapter II (the inequality of the arithmetic and geometric means). It is the source for the mean inequality in the proof, not for the statement above.

Quality pass:
- Q1 Mathlib duplicates: checked — no duplicate found; searched Mathlib for `^ 3 * _ ≤`, sums of fourth powers, `* (x + y + z) ≤`, and the squares `(x ^ 2 - y ^ 2) ^ 2` and `(x * y - y * z) ^ 2`. The step for one square is Mathlib's `two_mul_le_add_sq`, which is used.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched `TauCeti/` for the same shapes and found no duplicate; the private `mul_mul_add_add_le` in `SeibergWitten/LargeParameter/EnergyBound.lean` is a different bound for reals. Open pull requests were not searched.
- Q3 Hypotheses: changed — `mul_mul_mul_add_add_le`: `[Field K]` weakened to `[CommSemiring R] [ExistsAddOfLE R]`. Kept: `[LinearOrder R]`, false for a partial order (`ℂ`, `x = exp (π * I / 4)`, `y = z = 0`: it would say `0 ≤ -2`); `[IsStrictOrderedRing R]`, false for `ZMod 3` ordered by `0 < 1 < 2` (`x = 1`, `y = 2`, `z = 0`: it would say `2 ≤ 1`), and Mathlib's sum-of-squares lemmas such as `sum_mul_sq_le_sq_mul_sq` use the same class; over a commutative ring `[IsOrderedRing R]` is also enough, but that version does not cover `ℕ`; `[ExistsAddOfLE R]`, false for `ℕ[X, Y, Z]` with a linear order in which `X`, `Y`, `Z` violate the inequality. Such an order exists by Zorn's lemma: the right side minus the left side vanishes at `(1, 1, 1)`, so no nonzero multiple of it by a polynomial with coefficients in `ℕ` has all its coefficients in `ℕ`. The counterexamples are checked by hand, not in Lean.
- Q4 Section variables: checked — the theorem has its own binders and takes nothing from the `variable` line, which only the examples use.
- Q5 Proofs of at most 50 lines: checked — the proof has 10 lines.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
