# Blocking review findings on PR #61672 (head bfbca54b9ef)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The new public theorems are placed and named correctly, but the general ℕ→ℝ cast lemma `cast_sub_one_div_two` is hidden as `private` in a Paley file, and the same proof already appears inline in `Paley/Clique.lean`.

- `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean:65` — `private theorem cast_sub_one_div_two {n : ℕ} (hn : n % 2 = 1) : (((n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2` is general infrastructure: its statement uses only ℕ and ℝ, and its proof does not depend on Paley graphs. It is hidden in a leaf file, and `Paley/Clique.lean:82` re-proves the same cast inline. _Fix:_ Make it public in a general location upstream of both `Clique.lean` and this file, for example a `Nat` cast file or `Paley/Basic.lean`, generalised to any division ring of characteristic ≠ 2 (or kept over ℝ). Then use it in `Clique.lean` in place of the inline `have hk`.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

The new spectral-radius, simplified mixing-lemma and Paley edge-distribution theorems have no existing counterpart in Mathlib or TauCeti and reuse the existing API. The one exception is the private cast helper, which repeats a proof already inlined in Paley/Clique.lean.

- `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean:65` — The private `cast_sub_one_div_two` repeats the inline `hk` in `Paley/Clique.lean:81-83`: the same cast `(((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2`, proved with the same rewrite chain. This leaves two copies of the Paley degree cast. _Fix:_ Make it a public lemma in `Paley/Basic.lean` or `Paley/Spectrum.lean` (both upstream of `Clique.lean` and this file), and replace `Clique.lean`'s `have hk … := by rw [...]` with `rw [cast_sub_one_div_two (by omega)] at h`.
