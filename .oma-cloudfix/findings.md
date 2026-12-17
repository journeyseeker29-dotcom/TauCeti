# Roadmap README, GraphReconstruction section 2.1 and 2.2

### 2.1 Kelly's lemma for edges

Prove `kelly_lemma_edge`: for graphs `G`, `H` on `V` and any graph `F` on a finite type `W`,

- `(e(G) − e(F)) · G.copyCount F = ∑_{e ∈ E(G)} (G − e).copyCount F`, and the same identity for
  `labelledCopyCount`, with no hypothesis (for `e(F) ≥ e(G)` both sides are `0`);
- if `G` and `H` are edge-hypomorphic and `e(F) < e(G)`, then `G.copyCount F = H.copyCount F` and
  `G.labelledCopyCount F = H.labelledCopyCount F`.

Bondy–Murty, Lemma 2.24, for subgraph counts with `e(F) < e(G)` (as reproduced in Gardner's notes,
p. 6; its proof is their Exercise 2.7.13(a)); the proof is written here.

Route. A copy of `F` in `G` has exactly `e(F)` edges, and it is a subgraph of `G − e` exactly when
`e` is not one of them: the subgraphs of `G − e` are the subgraphs of `G` without the edge `e`,
with the same vertex sets. So each copy is counted by `e(G) − e(F)` of the edge-deleted subgraphs.
An injective homomorphism `F → G` maps the `e(F)` edges of `F` injectively to edges of `G`
(`SimpleGraph.Copy.mapEdgeSet`), and it is a homomorphism into `G − e` exactly when `e` is not one
of those images; each is counted `e(G) − e(F)` times. If `e(F) > e(G)` there is no copy. For
edge-hypomorphic graphs, `θ` is a bijection of the edge sets, so `e(H) = e(G)` and the sums for `G`
and `H` agree term by term after reindexing by `θ`, using the invariance of both counts under an
isomorphism of the host (as in 1.1); `e(G) − e(F) > 0` gives the conclusion.

**Checks.**

- The identity, labelled and unlabelled, holds for all 3093 pairs of a graph on `n ≤ 5` vertices
  (every labelled graph for `n ≤ 4`, one per class for `n = 5`) and a class `F` on at most `n`
  vertices.
- `e(F) < e(G)` is needed: for the edge-hypomorphic pair `G = P₃ ⊔ K₁`, `H = 2K₂` and `F = G`,
  `G.copyCount F = 1` and `H.copyCount F = 0`.

*Needs:* Mathlib `SimpleGraph.copyCount`, `SimpleGraph.labelledCopyCount`,
`SimpleGraph.Copy.mapEdgeSet`, `SimpleGraph.Iso.toCopy`, `Set.BijOn`.


### 2.2 Nash-Williams' lemma

Prove `nash_williams_lemma`: if `F ≤ G`, `G` and `H` are edge-hypomorphic and `G` and `H` are not
isomorphic (`IsEmpty (G ≃g H)`), then, in `ℤ`,

    arrowCount G G F − arrowCount G H F = (−1) ^ (e(G) − e(F)) * aut(G).

Bondy–Murty, Lemma 2.26 (as reproduced in Gardner's notes, p. 11, with the proof on slides 10–12
of Gardner's slides); the lemma is due to Nash-Williams (1978).

Route. *The sum over intermediate graphs.* For `F ≤ G` and any `H` on `V`,
`H.labelledCopyCount F = ∑_{F ≤ X ≤ G} arrowCount G H X`: by the Conventions the left side counts
the permutations `σ` with `F ≤ H.comap σ` (Tau Ceti `SimpleGraph.card_injective_hom_eq_sum_map_le`,
with `SimpleGraph.map_le_iff_le_comap`, and `Function.Embedding.equivOfFiniteSelfEmbedding`
for the passage from embeddings `V ↪ V` to permutations), and each such `σ` is counted once, at
`X = G ⊓ H.comap σ`, which satisfies `F ≤ X ≤ G`; conversely `G ⊓ H.comap σ = X ≥ F` gives
`F ≤ H.comap σ`.
*Inversion.* Write `f(X) = arrowCount G H X` and `g(X) = H.labelledCopyCount X` for `X ≤ G`, so
that `g(X) = ∑_{X ≤ Y ≤ G} f(Y)`. Exchanging the order of summation,

    ∑_{F ≤ X ≤ G} (−1)^(e(X) − e(F)) g(X) = ∑_{F ≤ Y ≤ G} f(Y) ∑_{F ≤ X ≤ Y} (−1)^(e(X) − e(F)),

and the inner sum is `1` if `Y = F` and `0` otherwise (Tau Ceti
`SimpleGraph.sum_neg_one_pow_ncard_edgeSet_sub_left`), so
`f(F) = ∑_{F ≤ X ≤ G} (−1)^(e(X) − e(F)) H.labelledCopyCount X`. The same holds with `G` in place
of `H`, and subtracting,

    arrowCount G G F − arrowCount G H F
      = ∑_{F ≤ X ≤ G} (−1)^(e(X) − e(F)) (G.labelledCopyCount X − H.labelledCopyCount X).

*The terms.* For `X < G`, `e(X) < e(G)` (a proper subset of a finite edge set), so the labelled
clause of 2.1, applied to `X` as a graph on `V`, makes the term `0`. For `X = G`,
`G.labelledCopyCount G = aut(G)` and `H.labelledCopyCount G = 0`: for a permutation `σ`,
`H.comap σ` is isomorphic to `H` (`SimpleGraph.Iso.comap`), so `e(H.comap σ) = e(H) = e(G)`, and
`G ≤ H.comap σ` then forces `G = H.comap σ`, which would make `σ` an isomorphism `G ≃g H`; with
`G` in place of `H` the permutations counted are exactly the automorphisms of `G`. With
`e(X) − e(F) = e(G) − e(F)` at `X = G` this is the claim.

**Checks.**

- The identity holds for all 72 triples `(G, H, F)` with `(G, H)` an ordered non-isomorphic
  edge-hypomorphic pair on `n ≤ 6` vertices and `F ≤ G`; in the example of the Conventions,
  `10 − 8 = 2`, `6 − 8 = −2`, `2 − 0 = 2`, with `aut(G) = 2` and `e(G) = 2`. For `G = K₁,₃` and
  `H = K₃ ⊔ K₁` (`aut(G) = 6`) the differences are `−6, 6, −6, 6` for `e(F) = 0, 1, 2, 3`.
- The sign is `(−1)^(e(G) − e(F))`, not `(−1)^e(F)`: for `G = K₁,₃` and `F = ⊥` the difference is
  `0 − 6 = −6`, while `(−1)^0 · 6 = 6`.
- The intermediate-sum identity holds for every graph `G` on at most four vertices, every `F ≤ G`
  and every `H` taken one from each isomorphism class.
- Each hypothesis is needed. Without `F ≤ G`: for `G = P₃ ⊔ K₁`, `H = 2K₂` and `F` the single edge
  `23`, both counts are `0`, while the right side is `−2`. Without non-isomorphism: `H = G` makes
  the left side `0`. Without edge hypomorphism: for `G` edgeless on three vertices, `H` a single
  edge and `F = ⊥`, the left side is `6 − 6 = 0`, while `(−1)^0 · aut(G) = 6`.

*Needs:* 2.1; Tau Ceti `SimpleGraph.sum_neg_one_pow_ncard_edgeSet_sub_left`,
`SimpleGraph.card_injective_hom_eq_labelledCopyCount`,
`SimpleGraph.card_injective_hom_eq_sum_map_le`; Mathlib `SimpleGraph.map_le_iff_le_comap`,
`SimpleGraph.Iso.comap`, `Function.Embedding.equivOfFiniteSelfEmbedding`.


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib

/-!
# Graph reconstruction: target signatures

The roadmap is `README.md`; this file is not the roadmap. It states the roadmap's main results
against the pinned Mathlib, with the few definitions they need: every theorem is `sorry`, every
definition has a real body. Every headline theorem of the README is statable at the pins and is
stated here.

All graphs are simple graphs on one finite vertex type `V`. Two graphs on `V` are compared through
their vertex-deleted subgraphs `G.induce {v}ᶜ`, labelled by the deleted vertex, or through their
edge-deleted subgraphs `G.deleteEdges {e}`, matched by a bijection between the two edge sets.
Copies of a graph `F` in `G` are counted by Mathlib's `G.copyCount F` (subgraphs of `G` isomorphic
to `F`) and `G.labelledCopyCount F` (injective homomorphisms from `F` to `G`); edges are counted by
`G.edgeSet.ncard`, and `Nat.card (G ≃g G)` is the number of automorphisms of `G`.
-/

open SimpleGraph

namespace TauCetiRoadmap.GraphReconstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Layer 1: hypomorphic graphs and Kelly's lemma -/

/-- 1.0. Two graphs on the same vertex type are hypomorphic when, for every vertex `v`, the
graphs they induce on the other vertices are isomorphic. The deleted vertex is the same on both
sides: the decks are matched by the identity of `V`. -/
def IsHypomorphic (G H : SimpleGraph V) : Prop :=
  ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({v}ᶜ : Set V))

/-- 1.0. A graph is reconstructible when every graph on its vertex type that is hypomorphic to it
is isomorphic to it. -/
def IsReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, IsHypomorphic G H → Nonempty (G ≃g H)

/-- 1.1. Kelly's lemma. Each copy of `F` in `G` survives in exactly the vertex-deleted subgraphs
`G - v` with `v` outside the copy, which gives the counting identity for unlabelled and for
labelled copies; hence hypomorphic graphs contain the same numbers of copies of every graph with
fewer vertices. -/
theorem kelly_lemma {W : Type*} [Fintype W] (G H : SimpleGraph V) (F : SimpleGraph W) :
    ((Fintype.card V - Fintype.card W) * G.copyCount F =
        ∑ v : V, (G.induce ({v}ᶜ : Set V)).copyCount F ∧
      (Fintype.card V - Fintype.card W) * G.labelledCopyCount F =
```

# Suggested.lean (lines 25-40)

```lean
/-! ## Layer 1: hypomorphic graphs and Kelly's lemma -/

/-- 1.0. Two graphs on the same vertex type are hypomorphic when, for every vertex `v`, the
graphs they induce on the other vertices are isomorphic. The deleted vertex is the same on both
sides: the decks are matched by the identity of `V`. -/
def IsHypomorphic (G H : SimpleGraph V) : Prop :=
  ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({v}ᶜ : Set V))

/-- 1.0. A graph is reconstructible when every graph on its vertex type that is hypomorphic to it
is isomorphic to it. -/
def IsReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, IsHypomorphic G H → Nonempty (G ≃g H)

/-- 1.1. Kelly's lemma. Each copy of `F` in `G` survives in exactly the vertex-deleted subgraphs
`G - v` with `v` outside the copy, which gives the counting identity for unlabelled and for
labelled copies; hence hypomorphic graphs contain the same numbers of copies of every graph with
```

# Suggested.lean (lines 64-109)

```lean
/-! ## Layer 2: edge reconstruction -/

/-- 2.0. Two graphs on the same vertex type are edge-hypomorphic when some map `θ` of `Sym2 V`
sends the edge set of `G` bijectively onto the edge set of `H` so that deleting an edge `e` from
`G` and deleting `θ e` from `H` give isomorphic graphs. -/
def IsEdgeHypomorphic (G H : SimpleGraph V) : Prop :=
  ∃ θ : Sym2 V → Sym2 V, Set.BijOn θ G.edgeSet H.edgeSet ∧
    ∀ e ∈ G.edgeSet, Nonempty (G.deleteEdges {e} ≃g H.deleteEdges {θ e})

/-- 2.0. A graph is edge-reconstructible when every graph on its vertex type that is
edge-hypomorphic to it is isomorphic to it. -/
def IsEdgeReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, IsEdgeHypomorphic G H → Nonempty (G ≃g H)

/-- 2.0. The number `|G → H|_F` of permutations `σ` of `V` that carry exactly the edges of `F` of
the graph `G` onto edges of `H`: the edges `uv` of `G` with `σ u σ v` an edge of `H` are exactly
the edges of `F`. -/
noncomputable def arrowCount (G H F : SimpleGraph V) : ℕ := by
  classical exact (Finset.univ.filter fun σ : Equiv.Perm V => G ⊓ H.comap σ = F).card

/-- 2.1. Kelly's lemma for edges. Each copy of `F` in `G` survives in exactly the edge-deleted
subgraphs `G - e` with `e` outside the copy, which gives the counting identity for labelled and
for unlabelled copies; hence edge-hypomorphic graphs contain the same numbers of copies of every
graph with fewer edges. -/
theorem kelly_lemma_edge {W : Type*} [Fintype W] (G H : SimpleGraph V) [DecidableRel G.Adj]
    (F : SimpleGraph W) :
    ((G.edgeSet.ncard - F.edgeSet.ncard) * G.copyCount F =
        ∑ e : G.edgeSet, (G.deleteEdges {(e : Sym2 V)}).copyCount F ∧
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.labelledCopyCount F =
        ∑ e : G.edgeSet, (G.deleteEdges {(e : Sym2 V)}).labelledCopyCount F) ∧
    (IsEdgeHypomorphic G H → F.edgeSet.ncard < G.edgeSet.ncard →
      G.copyCount F = H.copyCount F ∧ G.labelledCopyCount F = H.labelledCopyCount F) := by
  sorry

/-- 2.2. Nash-Williams' lemma. If `H` is edge-hypomorphic to `G` but not isomorphic to it, then
for every spanning subgraph `F` of `G`,
`|G → G|_F - |G → H|_F = (-1) ^ (e(G) - e(F)) * aut(G)`. -/
theorem nash_williams_lemma (G H F : SimpleGraph V) (hF : F ≤ G) (h : IsEdgeHypomorphic G H)
    (hGH : IsEmpty (G ≃g H)) :
    (arrowCount G G F : ℤ) - arrowCount G H F =
      (-1) ^ (G.edgeSet.ncard - F.edgeSet.ncard) * Nat.card (G ≃g G) := by
  sorry

/-- 2.3. Nash-Williams' criteria. A graph `G` is edge-reconstructible if for some spanning
subgraph `F` of `G` either (i) `|G → H|_F` is the same for every `H` edge-hypomorphic to `G`, or
(ii) `2 |F → G| < 2 ^ (e(G) - e(F)) * aut(G)`, where `|F → G|` is the labelled copy count. -/
```
