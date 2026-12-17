# Blocking review findings on PR #61603 (head ea29bfc2c28)

### 🟡 generality — request_changes  `claude/claude-opus-5-5`

The new definitions and the dual Cheeger results sit at the natural level, but the two new ordered-pair sum identities assume `CommSemiring` where their base lemmas hold over `Semiring`.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/QuadraticForm.lean:88` — `sum_sum_ite_adj_sq_add_sq` assumes `[CommSemiring R]`, but the identity needs only `add_comm` and `two_mul`. Its base lemma `dotProduct_mulVec_degMatrix_self` holds over `[Semiring R]`, so the description's claim that `CommSemiring` is that lemma's setting is false. _Fix:_ State it as `{R : Type*} [Semiring R] (u : V → R)` and close each edge with `noncomm_ring` (or `add_comm`/`two_mul`) instead of `ring`.
- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/Basic.lean:324` — `sum_sum_ite_adj_add_sq` assumes `[CommSemiring R]`, but `(u x+u y)^2 + (u y+u x)^2 = 2*(u x+u y)^2` holds in any semiring, the setting of its base lemma `dotProduct_mulVec_signlessLapMatrix_self`. _Fix:_ Weaken to `[Semiring R]` and use `noncomm_ring` in the `Sym2.ind` step.


### 🟡 naming — request_changes  `claude/claude-opus-5-5`

Three new public lemmas use the order `dotProduct_<matrix>_mulVec`, while their neighbours and a lemma added in the same PR use `dotProduct_mulVec_<matrix>` for the same expression. The other names follow the adjacent conventions and the roadmap.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/QuadraticForm.lean:96` — `dotProduct_degMatrix_mulVec_nonneg` reverses the word order of the adjacent `dotProduct_mulVec_degMatrix_self` for the same expression `x ⬝ᵥ (D *ᵥ x)`. _Fix:_ Rename to `dotProduct_mulVec_degMatrix_nonneg` and update all uses (`posSemidef_degMatrix`, DualCheeger.lean).
- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/QuadraticForm.lean:112` — `one_dotProduct_degMatrix_mulVec_one_pos` contradicts its sibling added in this PR, `one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset` (:105), which states a fact about the same expression; the sibling and `one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset` have no trailing `_one`. _Fix:_ Rename to `one_dotProduct_mulVec_degMatrix_pos`, and update `le_signlessBottom` and the docstrings.
- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/Basic.lean:333` — `dotProduct_signlessLapMatrix_mulVec_nonneg` reverses the word order of the adjacent `dotProduct_mulVec_signlessLapMatrix_self` (:314). _Fix:_ Rename to `dotProduct_mulVec_signlessLapMatrix_nonneg` and update `posSemidef_signlessLapMatrix`, DualCheeger.lean and the module docstring.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

The new definitions and quadratic-form lemmas are new and reuse `sum_sum_ite_adj_eq_sum_edgeFinset`, `dotProduct_mulVec_degMatrix_self`, `sum_degrees_eq_twice_card_edges` and `sum_sq_le_sum_mul_sum_of_sq_le_mul` correctly. One step of the peeling induction re-proves TauCeti's existing simp lemma `Real.abs_mul_sign` with a hand-written three-way case split.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/DualCheeger.lean:276` — In `bipartitenessRatio_mul_le`, the `hsub` branch for `v = i₀` proves `z i₀ - |z i₀| * Real.sign (z i₀) = 0` with a `lt_trichotomy` case split and `sign_of_neg`/`sign_of_pos`/`abs_of_*`. That re-derives the existing `Real.abs_mul_sign : |r| * sign r = r`. _Fix:_ Add `import TauCeti.Basic.Real.Sign` and close the branch with `simp only [z', s, hi₀, Real.abs_mul_sign, sub_self]` (or plain `simp [z', s, hi₀]`, since `Real.abs_mul_sign` is `@[simp]`).
