# Roadmap README, LaplacianEigenvaluesOfGraphs section 7.1

### 7.1 Effective resistances and the spectrum

The structure `Network` and the definitions `Network.weight`, `Network.laplacian`,
`Network.groundedLaplacian`, `Network.voltage` and `Network.effResistance` are copied verbatim
from ElectricalNetworksAndRandomWalks 1.1 and 2.1: the effective resistance `R(a ↔ z)` is the
diagonal entry at `a` of the inverse of the Laplacian with the row and column of `z` deleted, `0`
when `a = z`, and `0` on a disconnected network (the inverse of a singular matrix is `0`). Define
`unitNetwork G`, the network with conductance `1` on the edges of `G` and `0` elsewhere; its
Laplacian is `G.lapMatrix ℝ`.

Prove `sum_effResistance_eq`: on a connected graph,
`Σ_a Σ_z R(a ↔ z) = 2n Σ 1/νᵢ`, the last sum over the indices `i` with `i + 1 < n`, which by 1.2
are exactly the nonzero eigenvalues. Summed over unordered pairs this is the Kirchhoff index
formula `Kf(G) = n Σ_{i ≥ 2} 1/μᵢ`.

Route (proved here). Spielman (§12.1, p. 112) defines the effective resistance as
`(δ_a − δ_z)ᵀ L⁺ (δ_a − δ_z)` and writes the pseudoinverse as `L⁺ = Σ_{νᵢ ≠ 0} ψᵢψᵢᵀ/νᵢ` in an
orthonormal eigenbasis (Claim 11.8.2, p. 110). The two definitions agree: for `a ≠ z` the voltage
`v` of ElectricalNetworksAndRandomWalks 2.1 vanishes at `z` and satisfies `(Lv)_x = δ_a(x)` for
`x ≠ z`; since the entries of `Lv` sum to `0`, `Lv = δ_a − δ_z`, so `v − L⁺(δ_a − δ_z)` is
constant by 1.2, and `R(a ↔ z) = v(a) − v(z) = (δ_a − δ_z)ᵀ L⁺ (δ_a − δ_z)`. Summing over ordered
pairs, `Σ_a Σ_z (L⁺_aa + L⁺_zz − 2L⁺_az) = 2n tr L⁺ − 2·𝟙ᵀL⁺𝟙 = 2n tr L⁺`, because `L⁺𝟙 = 0`, and
`tr L⁺ = Σ_{νᵢ ≠ 0} 1/νᵢ`.

**Checks.**
- `Kₙ`: `R = 2/n` between distinct vertices, so the left side is `n(n − 1)·2/n = 2(n − 1)`, and
  the right side is `2n·(n − 1)/n`.
- The path `0 − 1 − 2`: resistances `1, 1, 2`, ordered sum `8`; eigenvalues `3, 1`, and
  `2·3·(1/3 + 1) = 8`.
- On one vertex both sides are `0`.
- Connectedness is needed: for `K₂` with an isolated vertex every grounded Laplacian is singular,
  so the left side is `0`, while the right side is `2·3·(1/2 + 0⁻¹) = 3`, with `0⁻¹ = 0` for the
  zero eigenvalue at index `1`.
- An exact rational computation over all connected graphs with at most seven vertices, with the
  grounded-inverse definition on the left and `Σ 1/νᵢ = tr (L + J/n)⁻¹ − 1` on the right,
  confirms the statement.

*Needs:* 1.1, 1.2; ElectricalNetworksAndRandomWalks 1.1 and 2.1 (the copied definitions, and the
remark of its scope section that the Laplacian of unit conductances is `G.lapMatrix ℝ`); Mathlib
`Matrix.IsHermitian.eigenvectorBasis`, `Matrix.mul_nonsing_inv`,
`Matrix.nonsing_inv_apply_not_isUnit`; Tau Ceti
`LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq`. (Proved here.)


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

# Suggested.lean (lines 151-216)

```lean
/-! ## Layer 7: the Kirchhoff index -/

/-- 7.1 (copied verbatim from ElectricalNetworksAndRandomWalks 1.1) A network on `V`: a
symmetric nonnegative conductance function. Loops `cond x x` are allowed; a pair `x ≠ y` with
`cond x y = 0` is not an edge. -/
structure Network (V : Type*) where
  /-- The conductance `c(x, y)` between `x` and `y`. -/
  cond : V → V → ℝ
  /-- Conductances are symmetric. -/
  symm : ∀ x y, cond x y = cond y x
  /-- Conductances are nonnegative. -/
  nonneg : ∀ x y, 0 ≤ cond x y

namespace Network

variable {V : Type*} [Fintype V] (N : Network V)

/-- 7.1 (copied verbatim from ElectricalNetworksAndRandomWalks 1.1) The weight
`c(x) = ∑ y, c(x, y)` of a vertex, a loop counted once. -/
def weight (x : V) : ℝ := ∑ y, N.cond x y

variable [DecidableEq V]

/-- 7.1 (copied verbatim from ElectricalNetworksAndRandomWalks 2.1) The Laplacian
`diag(c(x)) − (c(x, y))`. Loops cancel on the diagonal. -/
def laplacian : Matrix V V ℝ := Matrix.diagonal N.weight - Matrix.of N.cond

/-- 7.1 (copied verbatim from ElectricalNetworksAndRandomWalks 2.1) The Laplacian with the row
and column of `z` deleted. -/
def groundedLaplacian (z : V) : Matrix {x // x ≠ z} {x // x ≠ z} ℝ :=
  N.laplacian.submatrix Subtype.val Subtype.val

/-- 7.1 (copied verbatim from ElectricalNetworksAndRandomWalks 2.1) The voltage of the unit
current from `a` to `z`, grounded at `z`: the column of `a` of the inverse of the grounded
Laplacian, extended by `0` at `z`; it is `0` when `a = z`. -/
def voltage (a z : V) (x : V) : ℝ :=
  if ha : a = z then 0 else if hx : x = z then 0 else (N.groundedLaplacian z)⁻¹ ⟨x, hx⟩ ⟨a, ha⟩

/-- 7.1 (copied verbatim from ElectricalNetworksAndRandomWalks 2.1) The effective resistance
`R(a ↔ z)`: the voltage at `a` of the unit current from `a` to `z`. -/
def effResistance (a z : V) : ℝ := N.voltage a z a

end Network

section Kirchhoff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 7.1 The network of a simple graph with unit conductances: `c(x, y) = 1` when `x ~ y` and
`0` otherwise. -/
def unitNetwork (G : SimpleGraph V) [DecidableRel G.Adj] : Network V where
  cond x y := if G.Adj x y then 1 else 0
  symm x y := by simp only [G.adj_comm]
  nonneg x y := by split_ifs <;> norm_num

/-- 7.1 The Kirchhoff index: on a connected graph, the sum of the effective resistances over
all ordered pairs of vertices is `2 n` times the sum of the reciprocals of the nonzero Laplacian
eigenvalues, which sit at the indices `i` with `i + 1 < n`. -/
theorem sum_effResistance_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    ∑ a, ∑ z, (unitNetwork G).effResistance a z =
      2 * Fintype.card V *
        ∑ i ∈ univ.filter (fun i : Fin (Fintype.card V) => (i : ℕ) + 1 < Fintype.card V),
          (lapEigenvalues G i)⁻¹ := by
  sorry

end Kirchhoff
```
