# Roadmap README, SpectralGraphBounds section 5.1

### 5.1 Quenell's bound

Prove `lt_adjEigenvalues_of_le_diam`: let every vertex of `G` have degree at least `k ≥ 3`, let
`D = G.diam`, and let `2 ≤ m` with `4(m − 1) ≤ D`. Then

    λₘ > 2 √(k − 1) cos(π / (r + 1)),   r = ⌊D / (2(m − 1))⌋.

In Lean `m − 1` is the index `i` with `1 ≤ i` and `4 i ≤ G.diam`, and `r` is the natural-number
quotient `G.diam / (2 i)` (Quenell, Theorem 6.2, pp. 458–459). The case `m = 2` reads
`λ₂ > 2√(k − 1) cos(π/(⌊D/2⌋ + 1))` for `D ≥ 4`. Since `G.diam` is `0` for a graph that is not
connected, the hypothesis includes connectedness, as in the source, where the graph is connected.

Route, in three steps.

- *Disjoint test functions.* If `B₁, …, Bₘ` are sets of vertices, pairwise disjoint and with no
  edge between two of them, and `μ` bounds from below the largest eigenvalue of each induced
  graph `G[Bⱼ]`, then `λₘ(G) ≥ μ` (Quenell, Theorem 6.1, p. 456, stated there for balls; its
  proof uses only that the sets are disjoint with no edge between two of them). Extend a top
  eigenvector of each `G[Bⱼ]` by `0`: the `m` vectors are orthogonal, `xⱼᵀ A xₗ = 0` for
  `j ≠ l`, and every vector of their span has Rayleigh quotient at least `μ`; Tau Ceti's
  min–max theorem `LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner` gives `λₘ ≥ μ`.
- *Balls.* If every vertex has degree at least `k ≥ 3`, the ball `B(x₀, ρ)` of radius `ρ ≥ 1` has
  largest eigenvalue greater than `2√(k − 1) cos(π/(ρ + 2))` (Quenell, Theorem 5.2, p. 454). The
  test function is `f(x) = σ(dist(x₀, x))`, where `σ(0) = 1`, `σ(1) = λ/k` and
  `(k − 1) σ(j + 1) = λ σ(j) − σ(j − 1)` for `j ≥ 1`, for the value `λ` in `(0, 2√(k − 1))` at
  which `ρ + 1` is the first zero of `σ`, read as a function of a real variable. Writing `σ` as a
  damped sine shows that `λ > 2√(k − 1) cos(π/(ρ + 2))` (Quenell, Lemmas 4.1 and 4.2, p. 450),
  and `σ` decreases on `0, 1, …, ρ + 1` when `k ≥ 3` (Quenell, Lemma 4.3, p. 451). Monotonicity
  and the degree bound give `A f ≥ λ f` entrywise on the ball, so the Rayleigh quotient of `f` is
  at least `λ`.
- *Packing.* On a shortest path of length `D`, the vertices at positions `0, 2r, …, 2r(m − 1)`
  are pairwise at distance at least `2r`, so the balls of radius `r − 1` about them are disjoint
  with no edge between them; `r ≥ 2` because `4(m − 1) ≤ D`. The two previous steps with
  `ρ = r − 1` give the bound.

**Checks.**
- The 4-dimensional cube is 4-regular with diameter 4 and `λ₂ = 2`; the bound for `m = 2` is
  `2√3 cos(π/3) = √3 ≈ 1.73`.
- The prism over the 10-cycle (two 10-cycles joined by a perfect matching) is 3-regular with
  diameter 6 and `λ₂ = 1 + 2cos(π/5) ≈ 2.62`; the bound for `m = 2` is `2√2 cos(π/4) = 2`.
- As `D` grows, `2√(k − 1) cos(π/(⌊D/2⌋ + 1))` does not decrease and tends to `2√(k − 1)`.

*Needs:* 1.1; Mathlib `SimpleGraph.diam`, `SimpleGraph.dist`, `SimpleGraph.induce`,
`Real.cos`, `Real.sqrt`; Tau Ceti `LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner`.
(Proved here, following the cited route.)


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib

/-!
# Spectral graph bounds: target signatures

**This file is not the roadmap.** The roadmap is `README.md`. This file states the roadmap's
headline theorems against the pinned Mathlib and Tau Ceti, each with `sorry`, together with the
three definitions they need; every definition has a real body. Every headline theorem of the
README is statable at the pins and is stated here. The README's remaining targets, API lists and
Checks are not restated.

Graphs are Mathlib's `SimpleGraph V` on a `Fintype` with decidable equality and decidable
adjacency. Their adjacency eigenvalues are Mathlib's `Matrix.IsHermitian.eigenvalues₀` of the real
adjacency matrix `G.adjMatrix ℝ`, indexed by `Fin (Fintype.card V)` and sorted in nonincreasing
order, so index `0` carries the largest eigenvalue `λ₁` and index `Fintype.card V - 1` the
smallest `λₙ`. Bounds whose classical form divides by an eigenvalue or by a degree are stated
multiplied out, so that they hold also for graphs without edges. Colourings are quantified over
every `k` with `G.Colorable k` rather than through the `ℕ∞`-valued chromatic number, and the
diameter is Mathlib's `SimpleGraph.diam`, which is `0` for a graph that is not connected.
-/

noncomputable section

open SimpleGraph Finset

namespace TauCetiRoadmap.SpectralGraphBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Layer 1: the adjacency spectrum -/

/-- 1.1 The adjacency eigenvalues of `G`, with multiplicity, in nonincreasing order: index `0`
carries the largest one. -/
def adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀

/-- 1.1 The largest adjacency eigenvalue `λ₁` of a graph on a nonempty vertex type. -/
def largestEigenvalue [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  adjEigenvalues G ⟨0, Fintype.card_pos⟩

/-- 1.1 The smallest adjacency eigenvalue `λₙ` of a graph on a nonempty vertex type. -/
def smallestEigenvalue [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  adjEigenvalues G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- 1.2 The average degree is at most the largest eigenvalue: `2 |E| ≤ n λ₁`. -/
```

# Suggested.lean (lines 147-158)

```lean

/-! ## Layer 5: lower bounds from the diameter -/

/-- 5.1 Quenell's bound. If every vertex has degree at least `k ≥ 3`, `G` has diameter `D` and
`1 ≤ i` with `4 i ≤ D`, then the eigenvalue of index `i` (the `(i + 1)`-st largest) exceeds
`2 √(k - 1) cos (π / (⌊D / (2 i)⌋ + 1))`. -/
theorem lt_adjEigenvalues_of_le_diam (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (hdeg : ∀ v, k ≤ G.degree v) (i : Fin (Fintype.card V)) (hi : 1 ≤ (i : ℕ))
    (hD : 4 * (i : ℕ) ≤ G.diam) :
    2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((G.diam / (2 * (i : ℕ)) : ℕ) + 1)) <
      adjEigenvalues G i := by
  sorry
```
