# Roadmap README, GraphSymmetryAndCayleyGraphs section 6.1

### 6.1 Edge and vertex connectivity

- **Edge connectivity** (`edgeConnectivity_eq_of_isVertexTransitive`). A connected
  vertex-transitive `k`-regular graph on at least two vertices has edge connectivity `k` [GR,
  Lemma 3.3.3, p. 38]. `Nontrivial V` is required, since a single vertex has edge connectivity
  `⊤`.
- **Vertex connectivity** (`two_mul_succ_le_three_mul_vertexConnectivity`). A connected
  vertex-transitive `k`-regular graph on at least three vertices has `3 κ ≥ 2 (k + 1)` for its
  vertex connectivity `κ` [GR, Theorem 3.4.2, p. 40].

**Suggested proof:** for the edge connectivity, the edge atoms of `G` (minimal sets `A` with
`|∂A|` equal to the edge connectivity and `|A| ≤ n/2`) are pairwise disjoint or equal [GR, §3.3,
p. 38], hence blocks of imprimitivity; an atom of size `a ≥ 2` induces an `ℓ`-regular subgraph
with `ℓ ≤ a - 1`, so `|∂A| = a (k - ℓ) ≥ k`. The upper bound is Tau Ceti's
`SimpleGraph.edgeConnectivity_le_minDegree`. For the vertex connectivity, follow the theory of
fragments and atoms [GR, Lemma 3.4.3, Theorem 3.4.4 and Corollary 3.4.5, pp. 40–42]: for a
noncomplete graph, an atom `A` meets each of its images in all of `A` or not at all, so it is a
block of imprimitivity and induces a vertex-transitive subgraph; the neighbourhood `N(A)` is a
union of images of `A`, and counting the neighbours of a vertex of `A` inside and outside `A`
gives `κ = |N(A)| ≥ 2 (k + 1) / 3`. The complete graphs `Kₙ`, `n ≥ 3`, have `κ = n - 1 ≥ 2n/3` by
Tau Ceti's `SimpleGraph.vertexConnectivity_top`.

**Checks.**
- `Cₙ`, `n ≥ 3`: edge connectivity `2`, vertex connectivity `2`, and `3 · 2 ≥ 2 · 3`.
- `K₄`: `κ' = κ = 3`, and `3 · 3 ≥ 2 · 4`. The Petersen graph: `κ' = κ = 3`.
- Negative control: `K₂` has `κ = 1`, and `3 · 1 < 2 · 2`; the hypothesis `3 ≤ Fintype.card V`
  cannot be dropped.
- Negative control: the path `P₄` is connected, not vertex-transitive, and has edge
  connectivity `1` while its maximum degree is `2`.
- The `5`-regular graph of [GR, Figure 3.4, p. 40] attains `κ = 4 = 2 (5 + 1) / 3`.

*Needs:* 1.1; Tau Ceti `SimpleGraph.edgeConnectivity_le_minDegree`,
`SimpleGraph.vertexConnectivity_top`, `SimpleGraph.vertexConnectivity_le_edgeConnectivity`.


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

# Suggested.lean (lines 428-449)

```lean
/-! ## Layer 6: connectivity, matchings and cycles of vertex-transitive graphs -/

section Connectivity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-! ### 6.1 Edge and vertex connectivity -/

/-- **6.1 (Godsil–Royle, Lemma 3.3.3).** A connected vertex-transitive graph on at least two
vertices has edge connectivity equal to its degree. -/
theorem edgeConnectivity_eq_of_isVertexTransitive [Nontrivial V] (hG : G.Connected)
    (hvt : IsVertexTransitive G) {k : ℕ} (hk : G.IsRegularOfDegree k) :
    G.edgeConnectivity = k := by
  sorry

/-- **6.1 (Godsil–Royle, Theorem 3.4.2).** A connected vertex-transitive graph of degree `k`
on at least three vertices has vertex connectivity at least `2 (k + 1) / 3`. -/
theorem two_mul_succ_le_three_mul_vertexConnectivity (hG : G.Connected)
    (hvt : IsVertexTransitive G) {k : ℕ} (hk : G.IsRegularOfDegree k)
    (hV : 3 ≤ Fintype.card V) : (2 * (k + 1) : ℕ∞) ≤ 3 * G.vertexConnectivity := by
  sorry

```
