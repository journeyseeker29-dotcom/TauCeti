# Roadmap README, DistanceRegularGraphsCodesAndPolygons section 8.4 and 8.5

### 8.4 Generalized quadrangles

- **Generalized quadrangles** (`IsGeneralizedPolygon.isSRGWith_pointGraph`). For `m = 4` and
  order `(s, t)` with `s, t ≥ 1`, the point graph is strongly regular with parameters
  `((s + 1)(st + 1), s(t + 1), s − 1, t + 1)` [BH, Theorem 9.6.2, p. 131; GR, Lemma 10.8.1,
  p. 235].
- **The spectrum of a generalized quadrangle** (`IsGeneralizedPolygon.adjSpectrum_pointGraph`).
  `s + t` divides `st(s + 1)(t + 1)` and `s²(st + 1)`, and the point graph has spectrum
  `s(t + 1)` once, `s − 1` with multiplicity `st(s + 1)(t + 1)/(s + t)` and `−t − 1` with
  multiplicity `s²(st + 1)/(s + t)` [BH, Theorem 9.6.2, p. 131; GR, Lemma 10.8.2, p. 236].

**Suggested proof:** each point is on `t + 1` lines of `s` further points, which gives `k` and
`ℓ`; a noncollinear point sees one point on each of these lines, which gives `μ`; counting from
a line gives `v`. The spectrum and multiplicities are StronglyRegularAndMooreGraphs 1.2–1.3
applied to these parameters (`0 < μ`, and the point graph is not complete), with GraphSpectra 1.2
for the counts in `adjSpectrum`; the divisibility is the integrality of the multiplicities.

**Checks.**
- `GQ(2, 2)`: `(15, 6, 1, 3)` with spectrum `6¹ 1⁹ (−3)⁵`, matching `9 = 2 · 2 · 3 · 3/4` and
  `5 = 4 · 5/4`.
- `GQ(1, 1) = C_8`: point graph `C_4`, `(4, 2, 0, 2)`, with spectrum `2¹ 0² (−2)¹`.
- `GQ(1, 2)`: point graph `K_{3,3}`, `(6, 3, 0, 3)`, with multiplicities `12/3 = 4` and `3/3 = 1`.
- Negative control: `GQ(2, 3)` would need `5 ∣ 2 · 3 · 3 · 4 = 72`, which fails; no generalized
  quadrangle of order `(2, 3)` exists [GR, Lemma 10.8.4, p. 236].

*Needs:* 8.2; StronglyRegularAndMooreGraphs 1.2 and 1.3; GraphSpectra 1.2.


### 8.5 Higman's inequality

- **Higman's inequality** (`IsGeneralizedPolygon.higman`). A generalized quadrangle of order
  `(s, t)` with `s, t > 1` has `t ≤ s²` and `s ≤ t²` [GR, Lemma 10.8.3, p. 236; BH, Theorem
  12.9.3, p. 182; BCN, Theorem 6.5.1 (ii), p. 201].

**Suggested proof:** the point graph is strongly regular `(v, s(t + 1), s − 1, t + 1)` by 8.4,
with `√Δ = s + t`, `r = s − 1` and the smaller root `−t − 1`; it is neither complete nor edgeless.
The second inequality of StronglyRegularGraphsAndDesigns 2.4 (the Krein conditions in strongly
regular form) then reads `t(t + 1)(s − 1) ≤ s²(t + 1)(s − 1)`, so `t ≤ s²` as `s > 1`. The line
graph, the point graph of the colouring with the colours exchanged, has order `(t, s)` and gives
`s ≤ t²`.

**Checks.**
- `GQ(2, 4)` has `t = s²`, the equality case.
- For `1 ≤ s, t ≤ 7` the second Krein difference `(k + s')(r + 1)² − (s' + 1)(k + s' + 2rs')`,
  with `s' = −t − 1`, equals `(s − 1)(s² − t)(t + 1)`.
- Negative control: `GQ(2, 5)` would have point graph `(33, 12, 1, 6)`, whose second Krein
  difference is `(2 − 1)(4 − 5)(5 + 1) = −6 < 0`, and `t = 5 > s² = 4`.

*Needs:* 8.4; StronglyRegularGraphsAndDesigns 2.4.


# Suggested.lean (header, lines 1-45)

```lean
module

public import Mathlib
public import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Distance-regular graphs, perfect codes and generalized polygons: suggested statements

This file is not the roadmap: the roadmap is `README.md`, and this file is not an exhaustive
checklist. It states, against the pinned Mathlib and Tau Ceti and each with `sorry`, the headlines
of the README that carry a Lean name, each with every conclusion the README attaches to it,
together with the definitions their statements need. The README's other targets (the bound on
the number of points in 1.3, the remarks on degree two in 3.4) are stated there in prose with
their proof routes.

Conventions (README, Conventions): a symmetric association scheme with `d` classes is a class
function `rel : X → X → Fin (d + 1)` satisfying `IsAssocScheme`, with a family `E` of primitive
idempotents satisfying `IsPrimitiveIdempotents`; eigenmatrices, intersection numbers and Krein
parameters are the explicit formulas of AssociationSchemes. A distance-regular graph is
`IsDistanceRegular G`. The intersection numbers `b_i`, `a_i`, `c_i` of a graph are the largest
counts over the pairs of vertices at distance `i`, without choice. A generalized `m`-gon is a
connected bipartite graph of diameter `m` and extended girth `2m`; its points and lines are the
two colour classes of a `Coloring Bool`.

Results consumed from other roadmaps are not restated (README, Scope and ownership). The
definitions of other roadmaps that the statements need are verbatim local copies, each in a
section labelled with its owner and section: the sorted adjacency eigenvalues of
SpectralGraphBounds 1.1 (as GraphSpectra copies them), the adjacency spectrum and the Hamming and
Johnson graphs with their `DecidableRel` instances of GraphSpectra 1.2, 2.3 and 2.4, the schemes,
idempotents, eigenmatrices, intersection numbers, Krein parameters, inner distributions and
distance-regular graphs of AssociationSchemes 1.1, 1.2, 2.1, 2.3, 3.1, 4.1 and 6.2, the cometric
schemes of DelsarteTheoryOfCodesAndDesigns 4.1, the Moore number of StronglyRegularAndMooreGraphs
3.1, the perfect codes and distance distributions of BoundsOnCodes 1.2 and 5.1, and the designs
and incidence graphs of StronglyRegularGraphsAndDesigns 5.1 and 5.3.

Names: the theorems called `IsDistanceRegular.…` and `IsSRGWith.…` are declared here in the
namespace `SimpleGraph` of this file, while the predicates are
`AssociationSchemes.IsDistanceRegular` (the local copy) and Mathlib's `SimpleGraph.IsSRGWith`;
so `hG.card_adj_dist` does not resolve by dot notation in this file. In the library each theorem
is to live in the namespace of its predicate, `IsDistanceRegular` where AssociationSchemes places
it and `SimpleGraph.IsSRGWith`, where dot notation works.
-/

@[expose] public section

```

# Suggested.lean (lines 712-811)

```lean
/-! ## Layer 8: generalized polygons and symmetric designs -/

variable (G) in
/-- A **generalized `m`-gon**, as a bipartite graph: connected, `2`-colourable, of diameter `m`
and extended girth `2m`, with `m ≥ 2`. -/
structure IsGeneralizedPolygon (m : ℕ) : Prop where
  two_le : 2 ≤ m
  connected : G.Connected
  colorable : G.Colorable 2
  diam_eq : G.diam = m
  egirth_eq : G.egirth = (2 * m : ℕ)

variable (G) in
/-- A graph is **thick** when every vertex has degree at least `3`. -/
def IsThick : Prop := ∀ v, 3 ≤ G.degree v

variable (G) in
/-- A colouring has **order `(s, t)`** when lines (colour `true`) have degree `s + 1` and points
(colour `false`) have degree `t + 1`. -/
def HasOrder (c : G.Coloring Bool) (s t : ℕ) : Prop :=
  ∀ v, G.degree v = if c v then s + 1 else t + 1

variable (G) in
/-- The **point graph** (`b = false`) or **line graph** (`b = true`): the vertices of one colour,
adjacent when at distance `2`. -/
def pointGraph (c : G.Coloring Bool) (b : Bool) : _root_.SimpleGraph {v // c v = b} :=
  _root_.SimpleGraph.fromRel fun x y ↦ G.dist x y = 2

/-- Adjacency in a point graph is decidable. -/
instance instDecidableRelPointGraph (c : G.Coloring Bool) (b : Bool) :
    DecidableRel (G.pointGraph c b).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (G.dist x y = 2 ∨ G.dist y x = 2)))

/-- **The even equality case of the bipartite Moore bound** (README 7.3). A nonempty
`k`-regular graph, `k ≥ 3`, of extended girth `2m` with `bipartiteMooreBound k m` vertices is a
generalized `m`-gon, and `m ∈ {2, 3, 4, 6}`. -/
theorem isGeneralizedPolygon_of_card_eq [Nonempty V] {k m : ℕ} (hk : G.IsRegularOfDegree k)
    (hk3 : 3 ≤ k) (hg : G.egirth = (2 * m : ℕ)) (h : Fintype.card V = bipartiteMooreBound k m) :
    G.IsGeneralizedPolygon m ∧ m ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  sorry

namespace IsGeneralizedPolygon

variable {m : ℕ}

/-- **Orders** (README 8.1). A thick generalized `m`-gon has an order `(s, t)` for each
colouring, with `s = t` when `m` is odd. -/
theorem exists_hasOrder (hP : G.IsGeneralizedPolygon m) (hT : G.IsThick) (c : G.Coloring Bool) :
    ∃ s t, G.HasOrder c s t ∧ (Odd m → s = t) := by
  sorry

/-- **Point graphs are distance-regular** (README 8.2). For a thick generalized `m`-gon, the
point graph and the line graph are distance-regular of diameter `⌊m/2⌋`. -/
theorem isDistanceRegular_pointGraph (hP : G.IsGeneralizedPolygon m) (hT : G.IsThick)
    (c : G.Coloring Bool) (b : Bool) :
    IsDistanceRegular (G.pointGraph c b) ∧ (G.pointGraph c b).diam = m / 2 := by
  sorry

/-- **Generalized polygons of order `(s, s)` are distance-regular** (README 8.2). -/
theorem isDistanceRegular (hP : G.IsGeneralizedPolygon m) {c : G.Coloring Bool} {s : ℕ}
    (hc : G.HasOrder c s s) : IsDistanceRegular G := by
  sorry

/-- **The Feit–Higman theorem** (README 8.3). A generalized `m`-gon of order `(s, t)` with
`s, t > 1` has `m ∈ {2, 3, 4, 6, 8}`; for `m = 6` the product `st` is a square, and for `m = 8`
the number `2st` is a square. -/
theorem feit_higman (hP : G.IsGeneralizedPolygon m) {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 1 < s) (ht : 1 < t) :
    m ∈ ({2, 3, 4, 6, 8} : Finset ℕ) ∧ (m = 6 → IsSquare (s * t)) ∧
      (m = 8 → IsSquare (2 * s * t)) := by
  sorry

/-- **Generalized quadrangles** (README 8.4). The point graph of a generalized quadrangle of
order `(s, t)`, `s, t ≥ 1`, is strongly regular with parameters
`((s + 1)(st + 1), s(t + 1), s − 1, t + 1)`. -/
theorem isSRGWith_pointGraph (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (G.pointGraph c false).IsSRGWith ((s + 1) * (s * t + 1)) (s * (t + 1)) (s - 1) (t + 1) := by
  sorry

/-- **The spectrum of a generalized quadrangle** (README 8.4). For order `(s, t)`,
`s, t ≥ 1`: `s + t` divides `st(s + 1)(t + 1)` and `s²(st + 1)`, and the point graph has
spectrum `s(t + 1)` once, `s − 1` with multiplicity `st(s + 1)(t + 1)/(s + t)` and `−t − 1` with
multiplicity `s²(st + 1)/(s + t)`. -/
theorem adjSpectrum_pointGraph (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s + t) ∣ s * t * (s + 1) * (t + 1) ∧ (s + t) ∣ s ^ 2 * (s * t + 1) ∧
      (G.pointGraph c false).adjSpectrum = ((s : ℝ) * (t + 1)) ::ₘ
        (Multiset.replicate (s * t * (s + 1) * (t + 1) / (s + t)) ((s : ℝ) - 1) +
          Multiset.replicate (s ^ 2 * (s * t + 1) / (s + t)) (-(t : ℝ) - 1)) := by
  sorry

/-- **Higman's inequality** (README 8.5). A generalized quadrangle of order `(s, t)` with
`s, t > 1` has `t ≤ s²` and `s ≤ t²`. -/
theorem higman (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 1 < s) (ht : 1 < t) : t ≤ s ^ 2 ∧ s ≤ t ^ 2 := by
  sorry

end IsGeneralizedPolygon

```
