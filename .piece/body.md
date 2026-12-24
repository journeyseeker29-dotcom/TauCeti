Roadmap: Exercise

This is a made-up exercise that tests the writing tools; it is never filed.

It adds three statements on the arithmetic progression `n + c (i + 1)` with integers `n` and `c`:

```lean
theorem Int.sum_range_add_mul_succ_mul_two (n c : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (n + c * ((i : ℤ) + 1))) * 2 = 2 * m * n + c * m * (m + 1)
```

`Int.sum_Ico_add_mul_succ_mul_two` is the same sum over `a ≤ i < b`, and
`Int.sum_range_two_mul_ite_add_mul_succ` is the sum over the even indices below `2 m`.

Not included: sums over other index sets.

Proof: induction on the number of terms; the sum over an interval is the difference of two
initial sums.

Quality pass:
- Q1 Mathlib duplicates: …
- Q2 Tau Ceti duplicates, on main and in open PRs: …
- Q3 Hypotheses: …
- Q4 Section variables: n/a — the file has no `variable` line.
- Q5 Proofs of at most 50 lines: checked — the longest proof has 12 lines.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
