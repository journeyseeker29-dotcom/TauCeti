# Blocking review findings on PR #61837 (head a7f4b521e37)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The vertex-side cut characterisation and two general helpers are hidden as `private` even though the matching edge-side lemma is public. The isomorphism transport lemma states only cardinalities, while its docstring describes the boundary being carried onto the boundary of the image.

- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:331` — `le_vertexConnectivity` is a general cut characterisation of vertex connectivity that does not use vertex-transitivity, but it is `private` and stated through the private `nbhd`/`far`. Its edge twin `le_edgeConnectivity_iff_forall_le_card_edgeBoundary` is public. _Fix:_ Make `nbhd` (with `mem_nbhd`) a public definition in `Isoperimetric.lean` or `VertexConnectivity.lean`, and expose the result as a public lemma there, preferably an iff with the vertex-count clause; `far` can stay private.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:118` — `Iso.card_edgeBoundary_image` gives only the cardinality, although its docstring says the isomorphism carries the boundary onto the boundary of the image. The characteristic set-level lemma is missing, so later uses must redo the bijection. _Fix:_ Add `Iso.edgeBoundary_image : H.edgeBoundary (S.image e) = (G.edgeBoundary S).map (e.toEquiv.prodCongr e.toEquiv).toEmbedding` next to `edgeBoundary` in `Isoperimetric.lean`, and derive the `@[simp]` card lemma from it.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:109` — `Iso.mem_image_iff` is general infrastructure (it mentions only Mathlib types) but is hidden as `private`. _Fix:_ Make it a public lemma in its canonical home, or state the transport via `S.map e.toEmbedding` and use `Finset.mem_map_equiv`.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:68` — `exists_lexMin` is a pure `Finset`/`ℕ` lexicographic-minimum lemma with nothing graph-specific, hidden as `private`. _Fix:_ Relocate it as a public `Finset` lemma, or inline `exists_min_image` with `toLex` at its two call sites.


### 🟡 documentation — request_changes  `claude/claude-opus-5-5`

The module docstring and the public docstrings are mostly accurate, but three docstrings claim more than their statements prove and the module docstring's definition of a fragment does not make sense. All four fixes are text-only.

- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:125` — The `Iso.card_edgeBoundary_image` docstring says the isomorphism "carries the edge boundary of a vertex set onto the edge boundary of its image", which is a set-level claim. The theorem only proves that the two cardinalities are equal. _Fix:_ Reword to: "An isomorphism of graphs preserves the number of edge-boundary pairs: the image of `S` has as many boundary pairs as `S`."
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:395` — The `card_nbhd_add_one_le` docstring says `A` "has fewer than `n - 1` neighbours", which means `#N(A) ≤ n - 2`. The statement only gives `#N(A) + 1 ≤ n`, which means fewer than `n`. _Fix:_ Say "has at most `n - 1` neighbours" (or "fewer than `n`"), or strengthen the statement to `#(G.nbhd A) + 2 ≤ Fintype.card V`.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:285` — The `card_corner_add_card_far_add_card_inter` docstring says the left-hand cells "have together as many vertices as" the right-hand ones, which reads as an equality. The lemma only proves `≤`. _Fix:_ Say "have together at most as many vertices as `N(B)`, `B` and `far B ∩ far F`".
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:28` — The module docstring defines a fragment as "a nonempty vertex set `F` some vertex of which is neither in `F` nor adjacent to `F`". The vertex cannot belong to `F` and also not be in `F`. The same sentence also mixes the minimality condition on `κ₀` into the definition, so a fragment and an atom are not clearly separated. _Fix:_ Rewrite as: "A fragment is a nonempty vertex set `F` such that some vertex is neither in `F` nor adjacent to `F`. Let `κ₀` be the least number of outside neighbours of a fragment. A vertex atom is a fragment with `κ₀` outside neighbours and of least size `a`."


### 🟡 generality — request_changes  `claude/claude-opus-5-5`

The two main theorems and the edge-connectivity characterisation sit at the natural level. However, the public lemma `IsRegularOfDegree.le_card_edgeBoundary` assumes the whole graph is `k`-regular, when its proof only needs every vertex of `A` to have degree at least `k`.

- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:128` — `IsRegularOfDegree.le_card_edgeBoundary` requires `G.IsRegularOfDegree k`. The proof only uses `k * #A ≤ #(interedges A A) + #(edgeBoundary A)`, which already follows when every vertex of `A` has degree at least `k`. This makes the public lemma a special case of the natural minimum-degree statement. _Fix:_ Restate it as `theorem le_card_edgeBoundary_of_le_degree {k : ℕ} {A : Finset V} (hdeg : ∀ x ∈ A, k ≤ G.degree x) (hA : A.Nonempty) (h : ∀ x ∈ A, ∃ y ∉ A, G.Adj x y) : k ≤ #(G.edgeBoundary A)`. Derive `h1` from `sum_degree_eq_card_interedges_add_card_edgeBoundary` and `Finset.card_nsmul_le_sum` (or `sum_le_sum`), and call it in Mader's theorem with `fun x _ ↦ (hk x).ge`.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

Two general edge-boundary lemmas, `Iso.card_edgeBoundary_image` and `IsRegularOfDegree.le_card_edgeBoundary`, need only `Isoperimetric.lean` but sit in the vertex-transitive leaf file; move them next to the edge-boundary API they extend. The rest of the placement and all imports are fine.

- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:120` — `Iso.card_edgeBoundary_image` is a general fact (isomorphisms preserve edge-boundary size) that uses nothing about connectivity or transitivity. Leaving it in this leaf file hides it from other edge-boundary users, such as the `Isoperimetric/` subfiles. _Fix:_ Move it to `TauCeti/Combinatorics/SimpleGraph/Isoperimetric.lean`, near `edgeBoundary_mono`/`card_edgeBoundary_compl`. Move its helper `Iso.mem_image_iff` (line 112) with it rather than keeping that helper private here.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:131` — `IsRegularOfDegree.le_card_edgeBoundary` is a general regular-graph edge-boundary bound and a direct corollary of `IsRegularOfDegree.mul_card_eq_card_interedges_add_card_edgeBoundary`. It is misplaced in the vertex-transitive connectivity file. _Fix:_ Move it to `Isoperimetric.lean` right after `IsRegularOfDegree.mul_card_eq_card_interedges_add_card_edgeBoundary`.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

The proofs are well factored and commented, but two `calc` steps in the Watkins–Mader theorem finish with `push_cast; rfl`, which depends on an undocumented definitional equality between cast forms.

- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:579` — `by push_cast; rfl` closes the leftover goal by definitional unfolding of `ℕ∞` numerals/casts. Nothing documents why `push_cast` alone does not finish it, and the step will break if cast normal forms change. _Fix:_ Use `by norm_cast` or an explicit `Nat.cast_mul`/`Nat.cast_ofNat` rewrite. Better, replace the whole `calc` with one `exact_mod_cast` applied to the `ℕ` inequality composed with `hκ`.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean:581` — Same pattern: `push_cast; rfl` relies on undocumented definitional equality between cast forms. _Fix:_ Replace with `by norm_cast` or `(Nat.cast_mul ..)`, or remove it as part of a single `exact_mod_cast` chain.


### 🟡 quality-pass — request_changes  `claude/claude-opus-5-5`

The quality-pass block has all five lines, but the Q2 line opens `checked — no change` while its note admits a duplicate in the author's open PR #61826. The Q3 note keeps the private lemmas' hypotheses without counterexamples.

- Q2 opens `checked — no change`, but its note says the open PR #61826 also proves Mader's edge-boundary bound (`IsVertexTransitive.degree_le_card_edgeBoundary`, plus `Iso.edgeBoundary_map`), and the overlap is deferred to 'whichever of the two merges second'. That is an unfixed finding on a line that is not marked `declined`. _Fix:_ Either reuse #61826's lemmas or consolidate the two PRs, or start the Q2 line with `declined` and give the reason. Editing the description alone starts no new review: post the updated report as a reply on this thread, or reply here once the description is updated.
- `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean` — Q3 covers the private lemmas only with "each hypothesis is needed, for example `hF'`/`hFκ` ... and `hcard`". Kept hypotheses with no counterexample include `hG`/`hvt`/`hmin`/`hmin'` of `two_mul_card_le_card_nbhd`; `hmin`/`hA`/`hA'`/`hB`/`hBA`/`hAB` of `eq_of_isEdgeAtom`; `hmin`/`hmin'` of `IsAtom.eq` and `IsAtom.subset_nbhd`; `hmin` of `le_vertexConnectivity`; `hA`/`hA'` of `card_nbhd_add_one_le`; and `hs` of `exists_lexMin`. _Fix:_ For each of these hypotheses, give a counterexample, mark it as derived or dropped, or start the Q3 line with `declined` and say why. Post the updated report as a reply on this thread: a description edit alone starts no new review.
