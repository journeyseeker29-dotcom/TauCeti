Roadmap: Exercise

This is a made-up exercise that tests the writing tools; it is never filed. It has no roadmap text,
so there is no roadmap section to cite.

It adds three statements on the arithmetic progression `n + c (i + 1)` with integers `n` and `c`:

```lean
theorem Int.sum_range_add_mul_succ_mul_two (n c : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (n + c * ((i : ℤ) + 1))) * 2 = 2 * m * n + c * m * (m + 1)

theorem Int.sum_Ico_add_mul_succ_mul_two (n c : ℤ) {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (n + c * ((i : ℤ) + 1))) * 2 =
      ((b : ℤ) - a) * (2 * n + c * (a + b + 1))

theorem Int.sum_range_two_mul_ite_add_mul_succ (n c : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), (if i % 2 = 0 then n + c * ((i : ℤ) + 1) else 0) =
      m * n + c * m ^ 2
```

`Int.sum_range_add_mul_succ_mul_two` is the sum of the first `m` terms,
`Int.sum_Ico_add_mul_succ_mul_two` is the same sum over `a ≤ i < b`, and
`Int.sum_range_two_mul_ite_add_mul_succ` is the sum over the even indices below `2 m`.

The library already has `Nat.sum_range_add_mul_succ_mul_two`, the first statement for natural
numbers `n` and `c`. It does not give the integer statement, where `n` and `c` may be negative.

Not included: sums over other index sets, and coefficients in rings other than `ℤ`.

Proof: `Int.sum_range_add_mul_succ_mul_two` is an induction on `m`. For
`Int.sum_Ico_add_mul_succ_mul_two`, the sum over the interval is the difference of two initial sums
(`Finset.sum_Ico_eq_sub`), and the first theorem evaluates both.
`Int.sum_range_two_mul_ite_add_mul_succ` is an induction on `m`: each step adds two terms, of which
only the one with the even index counts. The even-odd splitting `Finset.sum_range_two_mul` of
Tau Ceti would also start this proof, but the sum over the even indices would still have to be
evaluated, so the direct induction is used and needs no further import.

Reference: none beyond the standard formula for the sum of an arithmetic progression; Mathlib's
`Finset.sum_range_id_mul_two` is the case of the natural numbers below `n`.

Quality pass:
- Q1 Mathlib duplicates: checked — no duplicate found; searched for sums over `range` and `Ico` with a summand of the form `a + b * _`, for `if` summands on even indices, and for "arithmetic progression" in `Mathlib/Algebra`. The nearest is `Finset.sum_range_id_mul_two`, for the natural numbers below `n`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched the checked-out library for the same shapes and for the names `sum_range_add_mul`, `sum_range_two_mul` and `sum_range_ite_even`. The nearest are `Nat.sum_range_add_mul_succ_mul_two`, for natural `n` and `c` only, and `Finset.sum_range_two_mul`, which splits a sum by parity but does not evaluate it.
- Q3 Hypotheses: checked — `Int.sum_Ico_add_mul_succ_mul_two` keeps `h : a ≤ b`: for `a = 1`, `b = 0`, `n = 1`, `c = 0` the left side is `0` and the right side is `-2`. `Int.sum_range_add_mul_succ_mul_two` and `Int.sum_range_two_mul_ite_add_mul_succ` have no hypotheses.
- Q4 Section variables: n/a — the file has no `variable` line.
- Q5 Proofs of at most 50 lines: checked — every proof is shorter than 50 lines.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
