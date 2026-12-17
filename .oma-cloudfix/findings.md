# Blocking review findings on PR #61672 (head b1ebf223f5a)

### 🟡 placement — request_changes  `claude/claude-opus-5-5`

The new file belongs in `Paley/` and its imports match its statements, but `nontrivialSpectralRadius_paleyGraph` is a pure spectral corollary that belongs in `Paley/Spectrum.lean`, not in the edge-distribution file.

- `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean:64` — `nontrivialSpectralRadius_paleyGraph` only re-reads `adjEigenvalues_paleyGraph`. It does not use the expander mixing lemma, `interedges`, or `Density`. Its natural home is `Paley/Spectrum.lean`, next to the eigenvalue result it restates, where other spectral users of the Paley graph would look for it. _Fix:_ Move `nontrivialSpectralRadius_paleyGraph` into `TauCeti/Combinatorics/SimpleGraph/Paley/Spectrum.lean`, after `adjEigenvalues_paleyGraph`. Then drop the `public import ...AdjMatrix.Eigenvalues` here if it is no longer needed directly, and update the module docstring's Main results.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

The 40-line main proof re-derives inline a weakening of the expander mixing bound that holds for every regular graph, and the spectral-radius proof closes with a long named-lemma `rwa` chain.

- `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean:115` — `hm` (`√(s t (1 - s/q)(1 - t/q)) ≤ √(s t)`) and the duplicated `hsq`/`htq` card bounds hold for any finite vertex type and any regular graph, but are proved inline in the Paley theorem, which hides a reusable corollary of the expander mixing lemma. _Fix:_ Add a general lemma next to `SimpleGraph.abs_card_interedges_sub_le` in `AdjMatrix/ExpanderMixing.lean` (e.g. `abs_card_interedges_sub_le_sqrt`: `|e(S,T) - d s t / n| ≤ β √(s t)`) and derive the Paley bound from it. Then only the re-centring step (`hshift`, `hcentre`) remains Paley-specific.
- `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean:79` — The second bullet closes with a brittle `rwa` chain: `adjEigenvalues_paleyGraph`, `Fin.val_mk`, `hcard`, `ite_eq_right` twice, `abs_of_nonpos`, `neg_div`, `neg_neg`. It depends on the exact shape of the `ite` nesting in `adjEigenvalues_paleyGraph` and on lemma names. _Fix:_ Rewrite with `adjEigenvalues_paleyGraph hF` only, then close with `simp`/`split_ifs` plus `omega`/`linarith`, or `grind`, the way the first bullet does. Alternatively, state a lemma `adjEigenvalues_paleyGraph_last` giving the value at index `q - 1` directly.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

The three new declarations have no TauCeti or Mathlib counterpart and reuse `SimpleGraph.abs_card_interedges_sub_le` and the spectral-radius API. However, the lower-bound branch of `nontrivialSpectralRadius_paleyGraph` re-derives the existing `TauCeti.smallestEigenvalue_paleyGraph` inline instead of using it.

- `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean:75` — The lower-bound branch evaluates `adjEigenvalues_paleyGraph` at index `⟨Fintype.card F - 1, _⟩` and repeats the rewrite chain (`Fin.val_mk, hcard, ite_eq_right (by omega)` twice) that is the body of `TauCeti.smallestEigenvalue_paleyGraph`. It also bypasses `SimpleGraph.nontrivialSpectralRadius_eq_max`, which already bounds `|smallestEigenvalue|` by the radius. _Fix:_ Replace the branch with `rw [nontrivialSpectralRadius_eq_max]; refine le_trans ?_ (le_max_right _ _); rw [smallestEigenvalue_paleyGraph hF, abs_of_nonpos (by linarith), neg_div, neg_neg]` (`Nonempty F` comes from `Field`).
