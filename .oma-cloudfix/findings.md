# Roadmap README, LaplacianEigenvaluesOfGraphs section 8.1 and 8.2

### 8.1 The signless bottom and the bipartiteness ratio

Define `signlessBottom G`, the infimum `σ(G)` of `xᵀ(D + A)x / xᵀDx` over the real vectors with
`xᵀDx > 0`, where `D = G.degMatrix ℝ` and `A = G.adjMatrix ℝ`; and `bipartitenessRatio G`, the
infimum `β(G)` over the vectors `y` with entries in `{−1, 0, 1}` and `Σ_v d(v)|y(v)| > 0` of
`Σ_{uv ∈ E} |y(u) + y(v)| / Σ_v d(v)|y(v)|` (Trevisan, *Lecture Notes on Graph Partitioning,
Expanders and Spectral Methods*, §6.1, p. 29, where the minimum is over `y ≠ 0` for a graph
whose normalized Laplacian is defined; requiring `Σ_v d(v)|y(v)| > 0` instead admits isolated
vertices and is this roadmap's adaptation). The sum over edges is half the sum over ordered
adjacent pairs. Since `xᵀ(D + A)x = Σ_{uv ∈ E} (x(u) + x(v))²`, both quotients are
nonnegative. Writing `y` as a set `S = {y ≠ 0}` split into `{y = 1}` and `{y = −1}`, the
numerator counts twice each edge inside one part and once each edge leaving `S`.

For a graph without isolated vertices `σ(G)` is `2 − λ`, with `λ` the largest eigenvalue of the
normalized Laplacian `I − D^(−1/2) A D^(−1/2)`; the definition here uses only `D` and `A`, so
isolated vertices are allowed (they contribute to neither side of either quotient). Without
edges both index sets are empty and both quantities are `0`.

**Checks.**
- `K₃`: `σ = 1/2` (the eigenvalues of `I + A/2` are `2, 1/2, 1/2`) and `β = 1/3`, attained at
  `y = (1, 1, −1)`.
- The 5-cycle: `σ = (3 − √5)/4 ≈ 0.191` and `β = 1/5`, attained at `y = (−1, −1, 1, −1, 1)`.
  `K₄`: `σ = 2/3`, `β = 1/3`.
- A bipartite graph with an edge, such as `K₂` or the 4-cycle, has `σ = β = 0`. A graph with an
  edge has `σ = 0` exactly when some component with an edge is bipartite; a graph without edges
  has the junk value `σ = 0`.
- `K₂` with an isolated vertex: `σ = β = 0`. A plausible wrong denominator `Σ_v |y(v)|` would give
  `β(K₂ + K₁) = 0` as well but `β(K₃) = 2/3`; the degree-weighted one gives `1/3`.

*Needs:* Mathlib `SimpleGraph.degMatrix`, `SimpleGraph.adjMatrix`,
`SimpleGraph.dotProduct_mulVec_degMatrix`, `SimpleGraph.dotProduct_mulVec_adjMatrix`, `iInf`.


### 8.2 The dual Cheeger inequality

Prove `signlessBottom_div_two_le_bipartitenessRatio`: `σ(G)/2 ≤ β(G) ≤ √(2σ(G))` (Trevisan,
lecture notes §6.1 and Lemma 6.1, pp. 28–31; for regular graphs Trevisan, "Max Cut and the
Smallest Eigenvalue", arXiv:0806.1978, Lemma 3 and inequality (8) of §5). No hypothesis is
needed: without edges both sides are `0`.

Route. Lower bound (Trevisan, notes §6.1): an admissible `y` is admissible for `σ`, with
`yᵀDy = Σ d(v)|y(v)|` and `Σ_{uv ∈ E}(y(u) + y(v))² ≤ 2 Σ_{uv ∈ E}|y(u) + y(v)|` because
`|y(u) + y(v)| ≤ 2`; so `σ ≤ 2β(y)` for every `y`. Upper bound (Trevisan, Lemma 6.1 and its
proof): for `x` with `xᵀDx > 0`, scaled so that `max |x(v)| = 1`, choose `t ∈ (0, 1]` with `t²`
uniform and let `y_t(v)` be the sign of `x(v)` where `|x(v)| ≥ t` and `0` elsewhere. Then
`E Σ d(v)|y_t(v)| = Σ d(v)x(v)²`, and for each edge
`E|y_t(u) + y_t(v)| ≤ |x(u) + x(v)|(|x(u)| + |x(v)|)`; Cauchy–Schwarz and
`Σ_{uv ∈ E}(|x(u)| + |x(v)|)² ≤ 2 Σ d(v)x(v)²` give
`E Σ_E |y_t(u) + y_t(v)| ≤ √(2 xᵀ(D + A)x / xᵀDx) · E Σ d(v)|y_t(v)|`. The notes then pick a `t`
with ratio at most the ratio of expectations, which needs the denominator positive for every `t`;
with isolated vertices it can vanish, but then the numerator vanishes too (every edge has both
ends of positive degree, hence `y_t = 0` on it), and the denominator is positive with positive
probability because its expectation is `xᵀDx > 0`, so such a `t` exists among those with positive
denominator. The threshold vectors are finitely many, so the expectation is a finite weighted sum
over the intervals between consecutive values of `x(v)²`. Taking the infimum over `x` gives
`β ≤ √(2σ)`.

**Checks.**
- `K₃`: `1/4 ≤ 1/3 ≤ 1`. The 5-cycle: `0.0955 ≤ 0.2 ≤ 0.618`. `K₄`: `1/3 ≤ 1/3 ≤ 1.155`, so the
  lower bound is attained.
- An exhaustive computation over all graphs with at most six vertices and an edge, with `β`
  computed exactly over all `3ⁿ` vectors, confirms both inequalities.

*Needs:* 8.1; Mathlib `Real.sqrt`, `Finset.sum_mul_sq_le_sq_mul_sq`, `iInf`, `ciInf_le`,
`le_ciInf`. (Proved here, following the cited route.)


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib

/-!
# Laplacian eigenvalues of graphs: target signatures

**This file is not the roadmap.** The roadmap is `README.md`. This file states the roadmap's
headline theorems against the pinned Mathlib and Tau Ceti, each with `sorry`, together with the
definitions they need; every definition has a real body. Every headline theorem of the README is
statable at the pins and is stated here. The README's routes and Checks are not restated.

Graphs are Mathlib's `SimpleGraph V` on a `Fintype` with decidable equality and decidable
adjacency, and `n = Fintype.card V`. The Laplacian is Mathlib's `G.lapMatrix ℝ`. Its eigenvalues
are Mathlib's `Matrix.IsHermitian.eigenvalues₀`, indexed by `Fin n` and sorted in nonincreasing
order: index `0` carries the largest eigenvalue and index `n - 1` the smallest, which is `0`. The
algebraic connectivity, the second smallest eigenvalue, is the value at index `n - 2`, and `0` by
convention when `n ≤ 1`. Numbers of connected components of induced subgraphs are `Nat.card`s.
The definitions of networks and effective resistance used in 7.1 are copied verbatim from the
roadmap ElectricalNetworksAndRandomWalks, Layers 1 and 2.
-/

noncomputable section

open SimpleGraph Finset Matrix

namespace TauCetiRoadmap.LaplacianEigenvaluesOfGraphs

/-! ## Layer 1: the Laplacian spectrum -/

section Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 1.1 The Laplacian eigenvalues of `G`, with multiplicity, in nonincreasing order: index `0`
carries the largest one and index `n - 1` the smallest. -/
def lapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀

/-- 1.1 The largest Laplacian eigenvalue of a graph on a nonempty vertex type. -/
def largestLapEigenvalue [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  lapEigenvalues G ⟨0, Fintype.card_pos⟩

/-- 1.1 The algebraic connectivity: the second smallest Laplacian eigenvalue, at index `n - 2`,
and `0` when `n ≤ 1`. -/
def algebraicConnectivity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 2 ≤ Fintype.card V then lapEigenvalues G ⟨Fintype.card V - 2, by omega⟩ else 0
```

# Suggested.lean (lines 218-246)

```lean
/-! ## Layer 8: the dual Cheeger inequality -/

section DualCheeger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 8.1 The bottom `σ(G)` of the signless Rayleigh quotient: the infimum of
`xᵀ (D + A) x / xᵀ D x` over the real vectors with `xᵀ D x > 0`, where `D` is the degree matrix
and `A` the adjacency matrix; `0` for a graph without edges, where no such vector exists. -/
def signlessBottom (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ⨅ x : {x : V → ℝ // 0 < x ⬝ᵥ (G.degMatrix ℝ *ᵥ x)},
    (x : V → ℝ) ⬝ᵥ ((G.degMatrix ℝ + G.adjMatrix ℝ) *ᵥ (x : V → ℝ)) /
      (x : V → ℝ) ⬝ᵥ (G.degMatrix ℝ *ᵥ (x : V → ℝ))

/-- 8.1 The bipartiteness ratio `β(G)`: the infimum, over the vectors `y` with entries in
`{-1, 0, 1}` and `∑ v, deg v |y v| > 0`, of `∑_{uv ∈ E} |y u + y v| / ∑ v, deg v |y v|`; the sum
over edges is half the sum over ordered adjacent pairs. It is `0` for a graph without edges. -/
def bipartitenessRatio (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ⨅ y : {y : V → ℝ // (∀ v, y v = -1 ∨ y v = 0 ∨ y v = 1) ∧ 0 < ∑ v, (G.degree v : ℝ) * |y v|},
    (∑ u, ∑ v, if G.Adj u v then |(y : V → ℝ) u + (y : V → ℝ) v| else 0) /
      (2 * ∑ v, (G.degree v : ℝ) * |(y : V → ℝ) v|)

/-- 8.2 The dual Cheeger inequality, in signless form: `σ(G) / 2 ≤ β(G) ≤ √(2 σ(G))`. -/
theorem signlessBottom_div_two_le_bipartitenessRatio (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessBottom G / 2 ≤ bipartitenessRatio G ∧
      bipartitenessRatio G ≤ Real.sqrt (2 * signlessBottom G) := by
  sorry

end DualCheeger
```
