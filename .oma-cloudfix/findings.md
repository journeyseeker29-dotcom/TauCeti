# Roadmap README, GraphSymmetryAndCayleyGraphs section 8.1

### 8.1 Whitney's isomorphism theorem

- **Whitney's isomorphism theorem** (`nonempty_iso_of_lineGraph_iso`). Finite connected graphs
  with isomorphic line graphs are isomorphic, unless one is `K₃` and the other `K_{1,3}`
  [KK, Theorem 5.2.8, p. 95].

**Suggested proof:** recover the vertices of `G` as the maximal cliques of `L(G)` coming from
stars, distinguished from triangles by the odd-triangle criterion; the exceptions are the small
graphs in which a triangle and a star have the same line graph.

**Checks.**
- `L(K₃) ≅ L(K_{1,3}) ≅ K₃`, while `K₃` and `K_{1,3}` are not isomorphic.
- `L(paw)` is the diamond and `L(K₄)` is the octahedron `K_{2,2,2}`.
- Negative control: `K₁` and `2K₁` have isomorphic (empty) line graphs and are not isomorphic;
  connectivity is needed.

*Needs:* Mathlib `SimpleGraph.lineGraph`, `SimpleGraph.Iso.lineGraph`.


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

# Suggested.lean (lines 535-561)

```lean
/-! ## Layer 8: line graphs and Whitney's theorems -/

section Whitney

/-- **8.1** The paw: a triangle `0, 1, 2` with the pendant edge `2 3`. -/
def pawGraph : _root_.SimpleGraph (Fin 4) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3)}

/-- **8.1** The diamond `K₄ - e`: the complete graph on four vertices without the edge `0 1`. -/
def diamondGraph : _root_.SimpleGraph (Fin 4) :=
  (⊤ : _root_.SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

variable {V W : Type*} [Finite V] [Finite W]

/-! ### 8.1 Whitney's isomorphism theorem -/

/-- **8.1 (Whitney; Knauer–Knauer, Theorem 5.2.8).** Connected graphs with isomorphic line
graphs are isomorphic, except for the pair `K₃`, `K_{1,3}`. -/
theorem nonempty_iso_of_lineGraph_iso {G : _root_.SimpleGraph V} {G' : _root_.SimpleGraph W}
    (hG : G.Connected) (hG' : G'.Connected) (e : G.lineGraph ≃g G'.lineGraph)
    (hexc : ¬ (Nonempty (G ≃g (⊤ : _root_.SimpleGraph (Fin 3))) ∧
        Nonempty (G' ≃g completeBipartiteGraph (Fin 1) (Fin 3))) ∧
      ¬ (Nonempty (G' ≃g (⊤ : _root_.SimpleGraph (Fin 3))) ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) :
    Nonempty (G ≃g G') := by
  sorry

```
