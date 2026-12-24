Roadmap: Exercise

This adds one lemma, the closed form of the sum of the numbers `6 i + 5` over `i < n`, in the new
file `TauCeti/Data/Nat/ExerciseSixMulAddFive.lean`. It is a made-up exercise that tests the writing
tools. It has no roadmap text, so no roadmap section is cited.

```lean
theorem Nat.sum_range_six_mul_add_five (n : ℕ) :
    ∑ i ∈ Finset.range n, (6 * i + 5) = n * (3 * n + 2)
```

Not included: the sum of an arithmetic progression with arbitrary first term and common difference.
The library has the case of common difference `2`, `Finset.sum_range_add_two_mul`; the statement
here has common difference `6` and is not an instance of it.

Proof: induction on `n`. The sum over the empty range is `0`. In the step,
`Finset.sum_range_succ` splits off the last term `6 n + 5`, the induction hypothesis rewrites the
rest, and `ring` checks `n (3 n + 2) + (6 n + 5) = (n + 1) (3 (n + 1) + 2)`.

Reference: none is followed; this is the elementary sum of a finite arithmetic progression. The
sum of `i` over `i < n` is `Finset.sum_range_id_mul_two` in Mathlib.

Quality pass:
- Q1 Mathlib duplicates: checked — no change (searched Mathlib for closed forms of sums over `range` with a linear summand, for `6 * _ + 5` and for arithmetic series by name; the nearest result is `Finset.sum_range_id_mul_two`, the sum of `i`).
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change (searched `TauCeti/` in this checkout for `6 * _ + 5`, `(3 * _ + 2)` and sums over `range` with a linear summand; the nearest result is `Finset.sum_range_add_two_mul`, with common difference `2`). Open PRs: declined — not run.
- Q3 Hypotheses: checked — `Nat.sum_range_six_mul_add_five` has no hypotheses and no instance arguments; its only argument is `n : ℕ`, which is needed to state it.
- Q4 Section variables: n/a — the file has no `variable` line.
- Q5 Proofs of at most 50 lines: checked — every proof is shorter than 50 lines.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
