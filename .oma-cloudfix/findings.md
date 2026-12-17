# Roadmap README, GraphSymmetryAndCayleyGraphs section 9.1

### 9.1 Frucht's theorem

- **Frucht's theorem** (`exists_cubic_aut_mulEquiv`). For every finite group `Γ` there is a
  finite graph in the same universe, every vertex of which has exactly three neighbours, with
  automorphism group isomorphic to `Γ` [B, p. 117; BW, Cameron, p. 142, after Theorem 5.1].

Supply also: every finite group is the automorphism group of a finite graph, without the degree
condition, by the same construction with paths in place of gadgets [KK, Theorem 7.4.1, p. 148;
BW, Cameron, Theorem 5.1, p. 142]. A target stated in prose.

**Suggested proof:** Frucht's construction: start from the coloured Cayley digraph of `Γ` with
respect to a generating set, and replace each coloured arc by an asymmetric cubic gadget that
encodes its colour and direction; then show every automorphism preserves the gadgets.

**Checks.**
- The trivial group: an asymmetric cubic graph exists (the Frucht graph, `12` vertices).
- Negative control: `K₂` has automorphism group `ZMod 2` but is not cubic; a cubic witness for
  `ZMod 2` needs more vertices.

*Needs:* 3.1; Mathlib `SimpleGraph.Iso`.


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

# Suggested.lean (lines 590-602)

```lean
/-! ## Layer 9: Frucht's theorem and asymmetry -/

section Frucht

/-! ### 9.1 Frucht's theorem -/

/-- **9.1 (Frucht; Biggs, p. 117; Cameron, p. 142).** Every finite group is the automorphism
group of a finite cubic graph. -/
theorem exists_cubic_aut_mulEquiv (Γ' : Type u) [Group Γ'] [Finite Γ'] :
    ∃ (V : Type u) (_ : Fintype V) (X : _root_.SimpleGraph V),
      (∀ v, (X.neighborSet v).ncard = 3) ∧ Nonempty ((X ≃g X) ≃* Γ') := by
  sorry

```
