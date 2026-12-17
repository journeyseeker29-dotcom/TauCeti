# Blocking review findings on PR #61826 (head 38ee71bc6d0)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The public targets and `Iso.edgeBoundary_map` are well placed, but three `private` helpers are general graph results (about odd components or edge boundaries) and should be public lemmas in their canonical files.

- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:96` — `exists_finset_oddComponents` is general infrastructure about the odd components of `H − U`, counted by `numOddComponents` (defined in `TutteBerge.lean`), but it is `private` in the Plesník file. Its proof does not use Plesník's argument. _Fix:_ Move it to `TauCeti/Combinatorics/SimpleGraph/Matching/TutteBerge.lean` as a public lemma, next to `even_card_add_ncard_add_numOddComponents`.
- `TauCeti/Combinatorics/SimpleGraph/Transitive/EdgeConnectivity.lean:76` — `le_card_edgeBoundary_of_forall_exists` is a general edge-boundary counting bound with no vertex-transitivity, but it is `private` in the Mader file. _Fix:_ Make it a public lemma in `TauCeti/Combinatorics/SimpleGraph/Isoperimetric.lean`, next to `sum_degree_eq_card_interedges_add_card_edgeBoundary`.
- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:64` — `sum_card_edgeBoundary_le` is a general bound on the boundaries of pairwise disjoint vertex sets, the same kind of result as `card_edgeBoundary_le_maxDegree_mul`, but it is `private` in the matching file. _Fix:_ Make it a public lemma in `Isoperimetric.lean`, beside `card_edgeBoundary_le_maxDegree_mul`.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

The two vertex-transitive matching results are in a new general-purpose file, `Matching/Extendable.lean`, instead of the existing `Matching/VertexTransitive.lean`, and a general odd-components lemma is hidden as `private` instead of living in `Matching/TutteBerge.lean`. The other placements fit their topics.

- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:215` — `IsVertexTransitive.exists_isPerfectMatching_adj` and the roadmap target `exists_maximum_matching_mem_edgeSet` are vertex-transitive matching results. They sit in `Extendable.lean`, a file named for a general topic whose module title is the vertex-transitive roadmap target. Their natural home, `Matching/VertexTransitive.lean`, already holds the sibling odd-order theorem `exists_isMatching_verts_eq_compl_singleton` and `isFactorCriticalOn_univ`, which these proofs use. _Fix:_ Move both theorems and the matching parts of the module docstring into `Matching/VertexTransitive.lean`, which would then import `Matching.Extendable` and `Transitive.EdgeConnectivity`. Leave `Extendable.lean` with only the general Plesník result, and drop its imports of `Matching.VertexTransitive` and `Transitive.EdgeConnectivity`, which are used only by the moved theorems.
- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:92` — `exists_finset_oddComponents` is a general fact about the odd components of `H − U` (pairwise disjoint nonempty vertex sets, `numOddComponents` of them, whose edges leaving them end in `U`). It has no Plesník-specific hypotheses and depends only on `numOddComponents`. Making it `private` in this file hides it from other users of Tutte sets. _Fix:_ Move it to `Matching/TutteBerge.lean` next to `numOddComponents_def` and `even_card_add_ncard_add_numOddComponents`, make it public, and give it a namespaced name.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

Proofs are well factored (all under 40 lines, with clear comments), but `exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary` relies on a long `simp only` that unfolds a definition and on a context-wide `rw ... at *`, and one `simpa` closes its goal by unfolding a local abbreviation.

- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:201` — `simp only [hH, deleteEdges_adj, hxy, true_and, not_not, Set.mem_sdiff, Set.mem_singleton_iff, Sym2.eq_iff, incidenceSet, Set.mem_ofPred_eq, Sym2.mem_iff] at hn` unfolds the definition `incidenceSet` and depends on the rfl lemma `Set.mem_ofPred_eq`: an 11-lemma chain that relies on how the set is encoded. _Fix:_ Use `simp [hH, deleteEdges_adj, hxy, Sym2.eq_iff] at hn` and go through the API lemma `mem_incidenceSet` instead of unfolding `incidenceSet`, or state the membership fact as a separate `have`.
- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:191` — `rw [card_erase_of_mem (by simpa using huv), card_neighborFinset_eq_degree] at *` rewrites every hypothesis, including the anonymous `this` facts, so it depends on the incidental local context. _Fix:_ Name the `card_image_le` facts and rewrite only those, e.g. `rw [...] at h1 h2`, or give `omega` explicitly stated card equalities.
- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:138` — `simpa [X, (hverts x).1 hx', hyU] using hxy` proves `X.Adj ⟨x,_⟩ ⟨y,_⟩` by unfolding the local `set X := ((⊤ : H.Subgraph).deleteVerts U).coe`. The goal closes only because of how simp unfolds that definition. _Fix:_ Rewrite with the Subgraph coe/deleteVerts adjacency lemmas explicitly (e.g. `Subgraph.coe_adj`, `Subgraph.deleteVerts_adj`) rather than unfolding `X`.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

`exists_finset_oddComponents` rebuilds component-support facts that existing Tau Ceti and Mathlib lemmas give, and repeats the inline odd-component boundary argument in `Petersen.lean`; the other new declarations are new and reuse existing API.

- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean:94` — `exists_finset_oddComponents` builds component vertex sets with `univ.filter (∃ hx, connectedComponentMk ⟨x, hx⟩ = c)` and reproves by hand the membership characterization (`hmemS`), nonemptiness (`hne`), disjointness (`hdisj`) and the claim that an edge leaving a set ends in `U`. Existing lemmas cover the first three, and `Petersen.lean:62-89` already proves the same facts inline with them (its `hsub` gives the last clause). _Fix:_ Define `S c := {v | v ∈ Subtype.val '' c.supp}` and use `ConnectedComponent.mem_image_val_supp_iff` for membership, `ConnectedComponent.eq_of_mem_image_val_supp` for disjointness and `ConnectedComponent.nonempty_supp` for nonemptiness. Better: make the odd-component lemma public next to `numOddComponents` (`Matching/TutteBerge.lean`) and use it in both this proof and `numOddComponents_le_ncard_of_isRegularOfDegree_three`.
