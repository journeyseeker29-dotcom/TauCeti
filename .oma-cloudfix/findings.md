# Blocking review findings on PR #61603 (head a287dd674c2)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The σ/β API is complete: `_def` by `(rfl)`, intro/elim lemmas, nonnegativity and simp `*_bot`; but a general degree-matrix quadratic-form nonnegativity lemma is hidden as `private` instead of exported from its canonical home.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/DualCheeger.lean:100` — `dotProduct_degMatrix_mulVec_nonneg` (0 ≤ xᵀ D x) is general degree-matrix infrastructure that does not depend on σ/β, yet it is `private` here. _Fix:_ Move it to `TauCeti/Combinatorics/SimpleGraph/LapMatrix/QuadraticForm.lean` as a public `posSemidef_degMatrix` (ordered ring, matching `posSemidef_signlessLapMatrix`) plus a real-valued nonnegativity corollary, and use it from this file.


### 🟡 attribution — request_changes  `claude/claude-opus-5-5`

The Trevisan lecture notes and arXiv paper are credited in the module docstring. The peeling-induction proof of `bipartitenessRatio_mul_le` closely adapts Tau Ceti's existing weighted-graph co-area proof, which the PR description names but the file does not.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/DualCheeger.lean:51` — The Implementation notes describe the discrete co-area argument as new. The proof of `bipartitenessRatio_mul_le` closely adapts `TauCeti.WeightedGraph.two_mul_cheegerConstant_mul_sum_le_sum_sum_mul_abs_sub` (`Combinatorics/WeightedGraph/Cheeger.lean`), and the file never credits it, although the PR description does. _Fix:_ Add a sentence to the Implementation notes saying the peeling induction follows `TauCeti.WeightedGraph.two_mul_cheegerConstant_mul_sum_le_sum_sum_mul_abs_sub`, adapted from positive values to `|z|` and sign vectors.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

The proofs are mostly well factored and robust. The exception is the private helper `abs_add_eq_abs_add_sub_sign`, whose nine case proofs rewrite whatever goal `norm_num` happens to leave and break if that output changes.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/DualCheeger.lean:243` — In `abs_add_eq_abs_add_sub_sign`, each sign case runs `norm_num [Real.sign_of_neg ha', ...]` and then `rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]; ring`. These positional `rw`s match whatever `abs` terms `norm_num` leaves, in whatever order. A change to the `norm_num`/`simp` set can reorder or reshape those terms and break the proof. The same pattern appears at roughly lines 250, 254, 260, 268, 278 and 284. _Fix:_ Remove the dependence on the shape of the `norm_num` output. Substitute the signs with `simp only [Real.sign_of_neg ha', Real.sign_of_pos hb', ...]`, then finish every case the same way, for example `rcases abs_cases (a + b) with h | h <;> rcases abs_cases (...) with h' | h' <;> linarith`, or with `grind` after the signs are substituted. Alternatively, apply the `abs_of_*` rewrites to the explicit terms before normalising.
