This PR proves Quenell's bound `SimpleGraph.lt_adjEigenvalues_of_le_diam` (roadmap `SpectralGraphBounds`, README §5.1 "Quenell's bound"; Quenell 1996, Theorem 6.2). If every vertex has degree at least `k`, `1 ≤ i` and `4 i ≤ D = G.diam`, then `2 √(k - 1) cos (π / (⌊D / (2 i)⌋ + 1)) < G.adjEigenvalues i`. It also adds the missing middle step of the route, the bound for balls (`SimpleGraph.lt_largestEigenvalue_induce_ball`, Quenell, Theorem 5.2). This closes milestone 5.1. Steps 1 and 3 of the route were already on `main` and are reused here: `exists_largestEigenvalue_induce_le_adjEigenvalues_of_separated_sets` (Theorem 6.1) and `exists_separated_balls_of_mul_le_diam` (the packing).

Proof sketch.
- *Balls.* Take the open ball of radius `r ≥ 2` around `c`, and suppose its vertices have degree `≥ k ≥ 2`. Let `σ` be the radial eigenfunction of the `k`-regular tree: `σ 0 = 1`, `k σ 1 = μ` and `(k - 1) σ (j + 2) = μ σ (j + 1) - σ j`.
  - For `μ ≤ k`, `σ` decreases while it is nonnegative. Cut off at its first nonpositive value, it gives a radial test vector `f = σ ∘ dist c` with `A f ≥ μ f` entrywise. This works because a vertex at distance `j + 1` has a neighbour at distance `j`, and its other neighbours are at distance `≤ j + 2`. The Rayleigh bound on the induced ball then gives `μ ≤ λ₁`.
  - At `μ₀ = 2 √(k - 1) cos θ`, `θ = π / (r + 1)`, the closed form `k sin θ √(k-1)^j σ j = k sin θ cos (jθ) + (k - 2) cos θ sin (jθ)` gives `σ r < 0`.
  - `σ r` depends continuously on `μ`, so `σ r < 0` still holds for some `μ > μ₀`, and the inequality is strict. Quenell locates the exact first zero instead; the continuity step avoids that.
  - For `k = 1` the bound is `0`, and the ball contains an edge.
- *Assembly.* Take `r = D / (2 i) ≥ 2`. The packing gives `i + 1` separated balls of radius `r`, and Theorem 6.1 transfers the ball bound to index `i`. When `k = 0`, connectivity (`D ≠ 0`) gives degree `≥ 1`, and the bound is the same.

Deviation from `Suggested.lean`: the hypothesis `hk : 3 ≤ k` is dropped, so the theorem is stated for every `k`. This makes it strictly stronger: every instance of the pinned statement follows from it. Quenell needs `k ≥ 3` only for his monotonicity lemma (Lemma 4.3) at his specific `μ`. Here monotonicity holds for every `μ ≤ k`. With `hk` kept and unused, the `unusedArguments` linter would fail. Every other binder and the conclusion match the pin. The namespace is `SimpleGraph`, as in the neighbouring files. The theorem uses Tau Ceti's existing `SimpleGraph.adjEigenvalues` and `largestEigenvalue`, not redefinitions.

After this PR, milestone 5.1 is complete. Nothing remains for it.

Roadmap: SpectralGraphBounds

<!--tauceti-target:v1 {"focus":"SpectralGraphBounds","id":"quenell-bound"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — no change; searched Mathlib `Combinatorics/SimpleGraph`, `Analysis/Matrix` and `LinearAlgebra/Matrix` for eigenvalue bounds of balls or induced subgraphs, regular-tree radial sequences and diameter bounds on eigenvalues. None exists. Mathlib has no `largestEigenvalue` for graphs.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. I looked for:
  - graph-level lower bounds of `largestEigenvalue` from a test vector with `μ f ≤ A f`. Only the matrix-level `Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec`, stated for the complex spectral radius, and the upper bound `Matrix.le_of_smul_le_mulVec` exist. The private helper instead reuses `dotProduct_mulVec_adjMatrix_le`, `submatrix_adjMatrix_induce`, `submatrix_mulVec_apply` and `mulVec_extend_zero`.
  - bounds for induced balls and radial or regular-tree sequences: `TreeWalkCount` counts walks and is not this eigenfunction.
  - `Quenell` across the tree: only `SeparatedSets` and `BallPacking`, both reused.
  - open PRs: screened by the lead on 2026-12-17; none covers this target.
- Q3 Hypotheses: declined — public statements are tight; three private hypotheses are kept without a counterexample, listed at the end.
  - `lt_adjEigenvalues_of_le_diam`:
    - `hk : 3 ≤ k` dropped.
    - `hdeg` kept: `P₅`, `k = 3`, `i = 1`, `D = 4` gives `λ₂ = 1 < √2`.
    - `hi` kept: the one-vertex graph with `k = i = 0` gives bound `0 = λ₀`.
    - `hD` kept: `K₃,₃` with `k = 3`, `i = 1`, `D = 2` gives bound `2√2 cos (π/2) = 0 = λ` at index 1.
    - instances needed to state.
  - `lt_largestEigenvalue_induce_ball`:
    - `hr` kept: `r = 1` on `K₂` with `k = 1` gives ball `{c}` and `0 < 0`.
    - `hk` kept: the one-vertex graph with `k = 0`, `r = 2` gives `0 < 0`.
    - `hdeg` kept: `K₂` with `r = 2`, `k = 3` gives `1 < √2` false.
    - `[DecidablePred]` and `[Nonempty]` on the ball are needed to state `largestEigenvalue`; `Nonempty` also follows from `hr`.
  - Private helpers:
    - Radial lemma: nonnegativity of `τ` dropped, now derived from `Antitone` and vanishing.
    - `treeSeq_succ_le`: `1 < k` weakened to `1 ≤ k`; `k = 1/2`, `μ = 0` gives `σ = 1, 0, 2`.
    - Every other kept private hypothesis has a counterexample. `mul_treeSeq_eq`'s `1 < k`: `k = 1`, `θ = π/2`, `j = 2` gives `0 ≠ -1`. Radial lemma `hτr`: constant `τ` on the ball `{c}`. `hrec`: `C₆`, `r = 2`, `μ = 2`. `hdeg`/`h0`: the one-vertex graph.
    - Declined:
      - `f ≥ 0` in `le_largestEigenvalue_induce_of_smul_le_mulVec` is believed droppable through M-matrix theory, but the only caller has it.
      - `Antitone τ` in the radial lemma: no counterexample found.
      - `2 ≤ k` and `μ ≤ k` in `le_largestEigenvalue_induce_ball_of_treeSeq` only exclude cases its single caller never uses.
- Q4 Section variables: checked — the one `variable` block (`V`, `[Fintype V]`, `[DecidableEq V]`, `G`, `[DecidableRel G.Adj]`) comes after the `treeSeq` lemmas. Every declaration after it uses all of these, so no `omit` is needed.
- Q5 Proofs of at most 50 lines: changed — the radial test-vector proof was split. The Rayleigh and restriction step is now the private `le_largestEigenvalue_induce_of_smul_le_mulVec`, and the cut-off step is `le_largestEigenvalue_induce_ball_of_treeSeq`. The longest proof is now 49 lines.

Files: new `TauCeti/Combinatorics/SimpleGraph/AdjMatrix/Quenell.lean` (395 lines), next to `SeparatedSets.lean`. It credits Quenell, *Eigenvalue comparisons in graph theory*, Pacific J. Math. 176 (1996), Lemmas 4.1–4.3 and Theorems 5.2, 6.2. No Mathlib material is vendored.

Verification: on a Linux runner I ran the targeted `lake build TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Quenell`, which succeeded with no warnings. `#print axioms` for both public theorems lists only `propext`, `Classical.choice` and `Quot.sound`. I did not run `lake test` or `lake lint`; CI runs them.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

