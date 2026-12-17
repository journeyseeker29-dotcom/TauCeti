# Roadmap README, GraphSymmetryAndCayleyGraphs section 6.2

### 6.2 Matchings

- **Odd order** (`exists_isMatching_verts_eq_compl_singleton`). In a connected vertex-transitive
  graph with an odd number of vertices, every vertex `v` is missed by a matching covering all the
  other vertices [GR, §3.5, p. 43, the remark before Theorem 3.5.1].
- **Every edge in a maximum matching** (`exists_maximum_matching_mem_edgeSet`). In a connected
  vertex-transitive graph every edge lies in a maximum matching [GR, Theorem 3.5.1, p. 43].

The even case, a perfect matching in a connected vertex-transitive graph of even order, is
MatchingTheory 5.2 and is not restated.

**Suggested proof:** [GR, Lemmas 3.5.2–3.5.3, pp. 43–44] on alternating paths: if some vertex
is missed by a maximum matching, vertex-transitivity puts every vertex in that situation, and
the lemmas then give a maximum matching missing exactly one vertex; for odd order a maximum
matching misses at least one vertex, and transitivity moves the missed vertex to `v`. The
Gallai–Edmonds structure is not needed.

**Checks.**
- `C₅`: deleting any vertex leaves `P₄`, which has a perfect matching.
- The Petersen graph has a perfect matching; every edge lies in one of its six perfect
  matchings.
- Negative control: `K_{1,2} = P₃` has odd order and is connected, not vertex-transitive, and the
  middle vertex is not missed by any matching covering both ends.
- Negative control: `3K₃` is vertex-transitive on `9` vertices and disconnected; deleting a
  vertex leaves `K₂` and two triangles, which have no perfect matching. Connectivity is needed.

*Needs:* 1.1; Mathlib `SimpleGraph.Subgraph.IsMatching`.


# Suggested.lean (header, lines 1-45)

```lean
module

public import Mathlib
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
public import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Graph symmetry and Cayley graphs: target signatures

This file is not the roadmap: the roadmap is `README.md`, and this file is not an exhaustive
checklist. It states, against the pinned Mathlib and Tau Ceti and each with `sorry`, the headlines
of the README that carry a Lean name, each with every conclusion the README attaches to it,
together with the definitions their statements need. The README's other targets (defining
lemmas, evaluation lemmas, supporting statements and the transitivity of the Johnson and Hamming
graphs) are stated there in prose with their locators or proof routes, and are not stated here.

Conventions (README, Conventions): a graph is `G : SimpleGraph V`; the automorphism group is
Mathlib's `G ≃g G`, acting on `V` through `RelIso.applyMulAction`; the Cayley graph of `S` in a
group is Mathlib's `SimpleGraph.mulCayley S`, in which `x` and `y` are adjacent when
`x⁻¹ * y ∈ S` for a symmetric `S` not containing `1`, so that left multiplication acts by
automorphisms. `IsVertexTransitive`, `IsEdgeTransitive`, `IsArcTransitive`, `IsWalkRegular`,
`IsSArc` and `IsSArcTransitive` are this roadmap's definitions.

Results consumed from other roadmaps are not restated (README, Scope and ownership). The
definitions of other roadmaps that the statements need are verbatim local copies, each in a
section labelled with its owner and section: the sorted adjacency eigenvalues of
SpectralGraphBounds 1.1, the Kneser graph of TopologicalCombinatorics 3.1, and the adjacency
spectrum, the Petersen graph and the spectral projections of GraphSpectra 1.2, 2.4 and 3.9.
-/

@[expose] public section

noncomputable section

universe u

open SimpleGraph Matrix Polynomial Module Filter Topology
open scoped Pointwise

namespace TauCetiRoadmap.GraphSymmetryAndCayleyGraphs

/-! ## Local copy: SpectralGraphBounds, 1.1 -/
```

# Suggested.lean (lines 440-466)

```lean
    G.edgeConnectivity = k := by
  sorry

/-- **6.1 (Godsil–Royle, Theorem 3.4.2).** A connected vertex-transitive graph of degree `k`
on at least three vertices has vertex connectivity at least `2 (k + 1) / 3`. -/
theorem two_mul_succ_le_three_mul_vertexConnectivity (hG : G.Connected)
    (hvt : IsVertexTransitive G) {k : ℕ} (hk : G.IsRegularOfDegree k)
    (hV : 3 ≤ Fintype.card V) : (2 * (k + 1) : ℕ∞) ≤ 3 * G.vertexConnectivity := by
  sorry

/-! ### 6.2 Matchings -/

/-- **6.2 (Godsil–Royle, §3.5, the remark before Theorem 3.5.1).** In a connected
vertex-transitive graph with an odd
number of vertices, every vertex is missed by a matching that covers all the other vertices. -/
theorem exists_isMatching_verts_eq_compl_singleton (hG : G.Connected)
    (hvt : IsVertexTransitive G) (hodd : Odd (Fintype.card V)) (v : V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v}ᶜ := by
  sorry

/-- **6.2 (Godsil–Royle, Theorem 3.5.1).** In a connected vertex-transitive graph every edge
lies in a maximum matching. -/
theorem exists_maximum_matching_mem_edgeSet (hG : G.Connected) (hvt : IsVertexTransitive G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ M : G.Subgraph, M.IsMatching ∧ e ∈ M.edgeSet ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard := by
  sorry
```
