# Roadmap README, GraphSymmetryAndCayleyGraphs section 6.3

### 6.3 Long cycles

- **Long cycles** (`exists_isCycle_three_mul_card_le_length_sq`). A connected vertex-transitive
  graph on `n ≥ 3` vertices has a cycle of length `ℓ` with `ℓ² ≥ 3n` [GR, Theorem 3.6.3, p. 47,
  after Babai].

**Suggested proof:** for degree `2` the graph is `Cₙ`. Otherwise it is `3`-connected by 6.1;
two longest cycles in a `3`-connected graph share at least three vertices [GR, Ch. 3,
Exercise 19, p. 55], and a set meeting all its images under a transitive group in at least three
points has at least `√(3n)` elements [GR, Lemma 3.6.2, p. 46].

**Checks.**
- `Cₙ`, `n ≥ 3`: the cycle has length `n`, and `n² ≥ 3n`.
- The Petersen graph has `9`-cycles but no Hamiltonian cycle; `9² = 81 ≥ 30`.
- Negative control: `K₁` and `K₂` are connected and vertex-transitive and have no cycle; the
  hypothesis `3 ≤ Fintype.card V` cannot be dropped.

*Needs:* 6.1; Mathlib `SimpleGraph.Walk.IsCycle`.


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

# Suggested.lean (lines 468-478)

```lean
/-! ### 6.3 Long cycles -/

/-- **6.3 (Babai; Godsil–Royle, Theorem 3.6.3).** A connected vertex-transitive graph on
`n ≥ 3` vertices has a cycle of length at least `√(3n)`. -/
theorem exists_isCycle_three_mul_card_le_length_sq (hG : G.Connected)
    (hvt : IsVertexTransitive G) (hV : 3 ≤ Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 3 * Fintype.card V ≤ c.length ^ 2 := by
  sorry

end Connectivity

```
