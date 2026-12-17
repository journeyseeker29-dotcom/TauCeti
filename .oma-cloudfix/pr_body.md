This PR proves that every edge of a finite connected vertex-transitive graph lies in a maximum matching (`SimpleGraph.exists_maximum_matching_mem_edgeSet`, Godsil–Royle, Theorem 3.5.1). This is the target "Every edge in a maximum matching" (`exists_maximum_matching_mem_edgeSet`) of section 6.2 (Matchings) of the GraphSymmetryAndCayleyGraphs roadmap README. The statement keeps the `Suggested.lean` signature (name, binders, conclusion), with `[Finite V]` for the finiteness assumption, as in the neighbouring odd-order theorem `SimpleGraph.exists_isMatching_verts_eq_compl_singleton` on `main`. With this PR both targets of section 6.2 are on `main`. Nothing remains for this milestone.

Proof sketch. Take a maximum matching `N`.
- **Some maximum matching misses a vertex.** Then `G` is factor-critical (`SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ`, on `main`). For an edge `uv`, take a matching covering exactly the vertices other than `u`; it is maximum. Trading its edge at `v` for `uv` (`SimpleGraph.Subgraph.IsMaximumMatching.exists_exchange`, on `main`) gives a maximum matching through `uv`.
- **Every maximum matching is perfect.** Then the order is even, and every edge lies in a perfect matching. This follows from two new results:
  - **Mader's theorem** (`SimpleGraph.IsVertexTransitive.degree_le_card_edgeBoundary`, Godsil–Royle, Theorem 3.3.2): in a finite preconnected vertex-transitive graph, every nonempty proper vertex set has at least `deg v` boundary pairs. Take a smallest nonempty proper set `A` among those with the fewest boundary edges (an atom). Posimodularity of the cut function (`TauCeti.IsSymmSubmodular.sdiff_add_sdiff_le` applied to `SimpleGraph.isSymmSubmodular_unitCutCapacity`) makes two distinct atoms of the same size disjoint. So the automorphisms act on `A`, every vertex of `A` has a neighbour outside `A`, and a degree count gives `|∂A| ≥ k`.
  - **A special case of Plesník's theorem** (`SimpleGraph.exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary`): if `G` has even order and every nonempty proper vertex set has at least `Δ(G)` boundary pairs, every edge `uv` lies in a perfect matching. Delete the edges at `u` other than `uv`. If the resulting graph had no perfect matching, Tutte's theorem (Mathlib's `SimpleGraph.tutte`) would give a set `U` with at least `|U| + 2` odd components (by parity, `SimpleGraph.even_card_add_ncard_add_numOddComponents`). Their `G`-boundaries have at least `Δ(|U| + 2)` pairs, but at most `Δ|U| + 2(deg u − 1)`.

New files:
- `TauCeti/Combinatorics/SimpleGraph/Transitive/EdgeConnectivity.lean`: Mader's bound.
- `TauCeti/Combinatorics/SimpleGraph/Matching/Extendable.lean`: the Plesník special case, `SimpleGraph.IsVertexTransitive.exists_isPerfectMatching_adj` (every edge of a finite preconnected vertex-transitive graph of even order lies in a perfect matching), and the target theorem.

One general lemma is added to `TauCeti/Combinatorics/SimpleGraph/Isoperimetric.lean`: `SimpleGraph.Iso.edgeBoundary_map`, which says that a graph isomorphism carries edge boundaries to edge boundaries.

Mader's bound is the content of the edge-connectivity target of section 6.1 of the same roadmap, stated here with `edgeBoundary` rather than `edgeConnectivity`. It is added because the even case of the 6.2 target consumes it. The even-order existence of a perfect matching (MatchingTheory 5.2) is not stated as a declaration. That existence result is the subject of the open Forgejo PR #16586; it follows from `SimpleGraph.IsVertexTransitive.exists_isPerfectMatching_adj` here, but this PR does not state it or duplicate its declaration.

Sources: Godsil–Royle, *Algebraic Graph Theory*, §3.3 and §3.5; W. Mader (1971); J. Plesník (1972); Lovász–Plummer, *Matching Theory*, Theorem 3.4.2. These are cited in the module docstrings. No Mathlib PR material is vendored.

Roadmap: GraphSymmetryAndCayleyGraphs

<!--tauceti-target:v1 {"focus":"GraphSymmetryAndCayleyGraphs","id":"vertex-transitive-maximum-matching"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I searched the pinned Mathlib under `Combinatorics/SimpleGraph` (`Matching.lean`, `Tutte.lean`, `Connectivity/`) for perfect or maximum matchings through a given edge, for edge-connectivity of vertex-transitive graphs, and for edge-boundary transport along isomorphisms. None exist. Mathlib's `tutte`, `IsMatching.map_ofLE`, `Iso.degree_eq` and `exists_maximal_degree_vertex` are reused.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. I grepped `TauCeti/` for `edgeBoundary`, `IsVertexTransitive`, `IsMaximumMatching`/`IsPerfectMatching` conclusions with a prescribed edge, `Mader`, `Plesn` and posimodularity. Posimodularity (`IsSymmSubmodular.sdiff_add_sdiff_le`, `isSymmSubmodular_unitCutCapacity`), the edge-boundary API, the Tutte–Berge parity lemma, `numOddComponents`, `isFactorCriticalOn_univ` and `exists_exchange` are reused rather than reproved. The lead screened open pull requests on 2026-12-17 and found no overlap.
- Q3 Hypotheses: declined — two of the 36 checks are not settled; every other kept hypothesis has the counterexample listed here. Instance arguments of `edgeBoundary` and `maxDegree` are needed to state the results.
  - `exists_maximum_matching_mem_edgeSet`:
    - `hG` declined: it can be dropped, since the components of a vertex-transitive graph are isomorphic connected vertex-transitive graphs. It is kept to match `Suggested.lean` and the odd-order theorem, because dropping it needs a component-restriction argument.
    - `[Finite V]` kept: the two-way infinite path has finite matchings of every size, so no matching has the largest `ncard`.
    - `hvt` kept: in the path `P₄` (a–b–c–d), the edge `bc` lies in no maximum matching.
  - `IsVertexTransitive.exists_isPerfectMatching_adj`:
    - `[Finite V]` declined: Tutte's theorem needs it, and I know no infinite counterexample.
    - `hvt` kept: `P₄`.
    - `hG` kept: `K₃ ⊔ K₃` has no perfect matching.
    - `heven` kept: `K₃`.
  - `exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary`:
    - `hb` kept: `P₄`.
    - `heven` kept: `K₃`, where every boundary has `2 = Δ` pairs.
  - `IsVertexTransitive.degree_le_card_edgeBoundary`:
    - `hvt` kept: `P₃` with `S = {end}` has 1 boundary pair, below the middle vertex's degree 2.
    - `hG` kept: `K₂ ⊔ K₂` with `S` one copy.
    - `hS` kept: `S = ∅`.
    - `hS'` kept: `S = univ`.
  - Private `eq_of_mem_of_isAtom` (all kept):
    - `hmin`: `K₂ ⊔ K₂` with `A = {x, z}`, `B = {x, w}`.
    - `hcard`: `C₄` with `A = {a, b}`, `B = {a, d}`.
    - `hB`: two triangles joined by an edge, with `A = {1, 2, 3}`, `B = {1, 2, 4}`.
    - `hBA`: `C₄` with `A = {a}`, `B = {a, b}`.
    - `hxA`/`hxB`: `C₄` with `A = {a}`, `B = {c}`.
  - Private `le_card_edgeBoundary_of_forall_exists` (all kept):
    - `hA`: `A = ∅`, `k = 1`.
    - `hdeg`: `K₂`, `k = 5`.
    - `hout`: `K₂`, `A = univ`.
  - Private `sum_card_edgeBoundary_le`:
    - `hSU` dropped (pairs ending in `U` are now bounded through `∂U` and the pairs inside `U`).
    - `hdisj` kept: two indices with `S = {x}` in `K₂`.
    - `hF` kept: `K₂`, `F = ∅`.
  - Private `not_isTutteViolator_of_maxDegree_le_card_edgeBoundary` (all kept):
    - `hb`: `G = H = K₁,₃`.
    - `heven`: `G = H = K₃`.
    - `hF`: `G = K₄`, `H = K₁,₃`, `F = ∅`.
    - `hFcard`: `G = K₄`, `H = K₁,₃`, `F` the 6 ordered pairs of the triangle.
  - Private `exists_finset_oddComponents`: `[Finite V]` declined. The construction uses it, and the only caller is finite.
- Q4 Section variables: checked — the `Counting` and `Plesnik` sections and the `EdgeConnectivity` file use all of their `variable` instances. `exists_finset_oddComponents` sits outside both sections with `[Finite V]` only.
- Q5 Proofs of at most 50 lines: changed — Mader's proof was split into the atom lemma, the counting lemma `le_card_edgeBoundary_of_forall_exists` and the main argument. The Plesník proof was split into `exists_finset_oddComponents`, `sum_card_edgeBoundary_le`, `not_isTutteViolator_of_maxDegree_le_card_edgeBoundary` and the main argument. Every proof is now under 40 lines.

Verification: I ran `lake build TauCeti.Combinatorics.SimpleGraph.Isoperimetric TauCeti.Combinatorics.SimpleGraph.Transitive.EdgeConnectivity TauCeti.Combinatorics.SimpleGraph.Matching.Extendable` on a Linux runner. It finished with "Build completed successfully", with no errors and no linter warnings. `#print axioms` for the five public declarations shows only `propext`, `Classical.choice` and `Quot.sound`. `lake test` and `lake lint` were not run; they are left to CI.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

