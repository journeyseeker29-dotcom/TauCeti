# Blocking review findings on PR #61603 (head 6f1ec5ddf47)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The surface is minimal: definitions are unexposed with `(rfl)` `_def` lemmas, the introduction and elimination API is complete, the `*_bot` lemmas are `@[simp]`, and there is no compatibility layer. One general degree-matrix fact is hidden as `private` in the dual-Cheeger file instead of being exported from its canonical home.

- `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/DualCheeger.lean:121` — `one_dotProduct_degMatrix_mulVec_one_pos` (`G ≠ ⊥ → 0 < 𝟙ᵀ D 𝟙`) mentions only `degMatrix` and `⊥`, and its proof does not depend on the signless bottom or the bipartiteness ratio. It is general infrastructure hidden as `private`. _Fix:_ Move it to `LapMatrix/QuadraticForm.lean` as a public lemma next to `dotProduct_degMatrix_mulVec_nonneg`. Preferably state the identity `𝟙 ⬝ᵥ (G.degMatrix R *ᵥ 𝟙) = 2 * #G.edgeFinset`, mirroring `one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset` in `AdjMatrix/Basic.lean:237`, and derive positivity from it.
