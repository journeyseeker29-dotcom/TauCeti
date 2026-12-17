# Blocking review findings on PR #61604 (head b1c865547de)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The new theorems have a sound public surface with no compatibility shims or missing annotations. However, the order isomorphism `Submodule K (W' ⧸ W.submoduleOf W') ≃o Set.Icc W W'` (the lattice isomorphism theorem for intervals) is general infrastructure, and the PR builds it only as a local `let` inside a proof instead of exporting it.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:149` — The proof of `mu_Icc_submodule` builds `f : Submodule K (W' ⧸ p) ↪o Set.Icc W W'` inline, together with its surjectivity `hsurj` and its endpoint values `hbot`/`htop`. Its statement mentions only Mathlib types and does not depend on Möbius functions, so it is general infrastructure that nothing else can reuse. _Fix:_ Extract it as a public `OrderIso` (for example `Submodule.quotientSubmoduleOfOrderIsoIcc (h : W ≤ W') : Submodule R (W' ⧸ W.submoduleOf W') ≃o Set.Icc W W'`) with `apply_bot`/`apply_top` (or `coe_apply`) lemmas, placed in a linear-algebra file (for example a new TauCeti file beside the quotient material). Then make `mu_Icc_submodule` apply `OrderEmbedding.mu_map` to that iso.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

`mu_Icc_submodule` rebuilds the correspondence theorem `Submodule K (W' ⧸ W.submoduleOf W') ≃o Set.Icc W W'` by hand inside its proof (`hW`, `hmem`, `f`, `hf`, `hsurj`, `hbot`, `htop`), even though Mathlib already has the order isomorphisms it composes from; `mu_bot_eq_mu_bot_top` likewise recomputes a range that `MapSubtype.orderIso` gives directly.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:145` — About 20 lines of the proof build the lattice correspondence `Submodule K (W' ⧸ p) ↪o Set.Icc W W'` by hand: `OrderEmbedding.ofMapLEIff`, a manual surjectivity proof that chains `comap_map_mkQ`, `map_comap_subtype` and `inf_eq_right`, and separate `hbot`/`htop` rewrite chains. This reusable fact is buried in the proof, and the named-lemma rewrite chains break easily when Mathlib renames lemmas. _Fix:_ Factor out a named order isomorphism `Submodule K (W' ⧸ W.submoduleOf W') ≃o Set.Icc W W'` (with `map_bot`/`map_top` simp lemmas), composed from `Submodule.comapMkQRelIso` and `Submodule.MapSubtype.orderIso W'`. Then apply `OrderIso.toOrderEmbedding` with `ordConnected_univ` in the main proof.
- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:69` — `hrange` re-proves `Set.range (MapSubtype.orderEmbedding t) = Set.Iic t` element by element, even though the embedding is defined as `MapSubtype.orderIso t`, whose codomain is exactly `{p' // p' ≤ t}`. This is the same hand-rolled correspondence as in `mu_Icc_submodule`. _Fix:_ Derive the range from `(MapSubtype.orderIso t).surjective` (for example via `Subtype.range_coe` after composing). Better, reuse the factored order isomorphism suggested above so that both Möbius reductions follow one pattern.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

The hyperplane count, the bounded-locally-finite finiteness lemma and the subspace Möbius values appear new, and the PR reuses mu_map and the coatom recurrence. However, `mu_bot_eq_mu_bot_top` re-proves that Mathlib's `Submodule.mapIic` is onto `Set.Iic t` instead of using that iso with the existing `OrderIso.mu_eq_mu_of_Icc`.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:67` — `mu_bot_eq_mu_bot_top` uses a six-line `ext` proof (`hrange`) to show that the range of `MapSubtype.orderEmbedding t` is `Iic t`, then rewrites with `mu_map`. Mathlib's `Submodule.mapIic t : Submodule R t ≃o Set.Iic t` already provides this, and TauCeti's `OrderIso.mu_eq_mu_of_Icc` turns an interval iso directly into equal Möbius values. _Fix:_ Prove it as `(OrderIso.mu_eq_mu_of_Icc (𝕜 := 𝕜) e).symm` with `e : Set.Icc (⊥ : Submodule R t) ⊤ ≃o Set.Icc ⊥ t`, where `e := (Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans (OrderIso.Set.univ.trans ((Submodule.mapIic t).trans (Set.orderIsoOfEq _ _ Set.Icc_bot.symm)))`. Then drop `hrange` and the `mu_map` rewrite.
