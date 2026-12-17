This PR proves the two headline connectivity theorems of vertex-transitive graphs: Mader's theorem `SimpleGraph.edgeConnectivity_eq_of_isVertexTransitive` (a connected vertex-transitive `k`-regular graph on at least two vertices has edge connectivity `k`) and the Watkins–Mader bound `SimpleGraph.two_mul_succ_le_three_mul_vertexConnectivity` (on at least three vertices, `2 (k + 1) ≤ 3 κ`). Both go in a new leaf file, `TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexTransitive.lean`.

Roadmap target: `GraphSymmetryAndCayleyGraphs` README, §6.1 "Edge and vertex connectivity". It covers both named targets of the milestone, with the Suggested.lean statements kept as they are. After this PR nothing in §6.1 is left open. The rest of Layer 6 (matchings and cycles) is separate work.

Proof sketch (Godsil–Royle §§3.3–3.4):
- Edge connectivity. A new characterisation, `le_edgeConnectivity_iff_forall_le_card_edgeBoundary`, uses the existing min-cut formula for edge reachability (`edgeReachability_eq_pairMinimumValue_unitCutCapacity`). It says that `k ≤ λ(G)` exactly when every nonempty proper vertex set has at least `k` pairs in its `edgeBoundary`.
  - Pick an edge atom `A`: a set with the smallest boundary, and the fewest vertices among those.
  - The cut function is submodular (`isSymmSubmodular_unitCutCapacity`), so two such atoms that meet are equal.
  - Automorphisms carry `A` to atoms (`Iso.card_edgeBoundary_image`), so every vertex of `A` has a neighbour outside `A`.
  - Counting pairs inside and leaving `A` then gives `k ≤ |∂A|` (`IsRegularOfDegree.le_card_edgeBoundary`). The upper bound is the existing `edgeConnectivity_le_degree`.
- Vertex connectivity. Complete graphs follow from `vertexConnectivity_top`. Otherwise:
  - Take fragments (nonempty `F` with some vertex neither in `F` nor adjacent to it) and a vertex atom `A`: a fragment with the fewest neighbours `κ₀`, and the fewest vertices `a` among those.
  - Crossing lemma: count the cells of the 3×3 partitions of two fragments. It shows that an atom meeting a fragment lies inside it.
  - So images of `A` are disjoint or equal. The neighbourhood of an atom is a union of atoms, and that gives `2a ≤ κ₀`. If `N(A)` were a single atom `B`, then `N(B)` would contain `A` and also a disjoint atom through the far side of `A`.
  - Counting the neighbours of one vertex of `A` gives `k + 1 ≤ a + κ₀`.
  - Finally `κ₀ ≤ κ(G)`, because deleting fewer than `κ₀` vertices leaves `G` connected.

All of the fragment and atom machinery is `private` and specific to this argument. The public results are the two targets and three general edge-boundary lemmas.

Roadmap: GraphSymmetryAndCayleyGraphs

<!--tauceti-target:v1 {"focus":"GraphSymmetryAndCayleyGraphs","id":"vertex-transitive-connectivity"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I searched `Mathlib/Combinatorics/SimpleGraph` and `Mathlib/Data/Finset` for edge/vertex connectivity of transitive graphs, edge-boundary transport under isomorphisms, cut characterisations of connectivity, and membership in an image under an equivalence. Mathlib has only `Finset.mem_map_equiv` (for `map`, not `image`). Edge boundaries, cut submodularity and the min-cut formula are reused from Tau Ceti.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. I compared defining formulas, not just names, against `Isoperimetric.lean` (`edgeBoundary`, `mul_card_eq_card_interedges_add_card_edgeBoundary`, `Preconnected.edgeBoundary_nonempty`, reused), `PairCutCapacity`/`CutCapacity` (submodularity, reused), `Menger/CutValue` (min-cut formula, reused), `Separator`/`SetSeparator` and `VertexConnectivity` (no vertex-neighbourhood-of-a-set notion, so `nbhd`/`far` are private), and grepped for atoms, fragments, Mader and Watkins. Open PRs were screened on GitHub and Forgejo on 2026-12-17: none targets §6.1. One overlap is my own open #61826 (a §6.2 matching result), which proves Mader's edge-boundary bound as a helper (`IsVertexTransitive.degree_le_card_edgeBoundary`, plus `Iso.edgeBoundary_map`). This PR is the §6.1 home of that result. Whichever of the two merges second will be rebased to reuse the other's lemmas instead of keeping a second copy.
- Q3 Hypotheses: checked. `[DecidableEq V]` was dropped from both target theorems: the statements elaborate without it, and the proofs use `classical`.
  - `edgeConnectivity_eq_of_isVertexTransitive` keeps all of its hypotheses:
    - `[Nontrivial V]`: with one vertex, `λ = ⊤ ≠ 0`.
    - `hG`: two disjoint triangles have `λ = 0`, `k = 2`.
    - `hvt`: a connected cubic graph with a bridge has `λ = 1`.
    - `hk`: `K₂` with `k = 2`.
    - `[Fintype V]` and `[DecidableRel G.Adj]` are needed to state `IsRegularOfDegree`.
  - `two_mul_succ_le_three_mul_vertexConnectivity` keeps all of its hypotheses:
    - `hV`: `K₂` has `3 · 1 < 2 · 2`.
    - `hG`: two disjoint triangles have `κ = 0`.
    - `hvt`: a connected cubic graph with a bridge has `κ = 1` and `3 < 8`.
    - `hk`: `K₃` with `k = 5`.
    - `[Fintype V]` and `[DecidableRel G.Adj]` are needed to state the theorem.
  - `IsRegularOfDegree.le_card_edgeBoundary`:
    - `hA`: `A = ∅` in `K₂` with `k = 1` has boundary size `0`.
    - `h`: `A = univ` in `K₂` has boundary size `0 < 1`.
    - `hk`: `K₂`, `A = {x}`, `k = 5`.
  - `le_edgeConnectivity_iff_forall_le_card_edgeBoundary` and `Iso.card_edgeBoundary_image`: `[Fintype _]`, `[DecidableEq _]` and `[DecidableRel _]` are needed to state `edgeBoundary`.
  - Private lemmas: each hypothesis is needed, for example `hF'`/`hFκ` in the crossing lemma (a set with empty far side need not contain the atom) and `hcard` in `le_vertexConnectivity` (the vertex-count clause of `IsVertexConnected`). `two_mul_le_of_isAtom` takes only `hmin'`, after `hmin` was removed.
- Q4 Section variables: checked — the file builds without `unusedSectionVars` warnings. `[DecidableEq V]` is scoped to the two sections that need it, and `Iso.mem_image_iff` uses `omit`.
- Q5 Proofs of at most 50 lines: changed — I split the vertex theorem into `card_nbhd_add_one_le`, `degree_add_one_le`, `le_vertexConnectivity`, `two_mul_card_le_card_nbhd` and the crossing lemma `subset_of_inter_nonempty`. The longest proof (`two_mul_card_le_card_nbhd`) has 45 lines, with comments marking its two cases.

Verification: `lake build TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexTransitive` completed successfully on a Linux runner with no warnings. `#print axioms` for both main theorems and the three public lemmas lists only `propext`, `Classical.choice` and `Quot.sound`. I did not run `lake test` or `lake lint`; they are left to CI.

References: C. Godsil, G. Royle, *Algebraic Graph Theory*, §3.3 (edge connectivity) and §3.4 (vertex connectivity, fragments and atoms). W. Mader (1971). M. E. Watkins (1970).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

