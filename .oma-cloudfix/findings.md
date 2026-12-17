# Roadmap README, StronglyRegularAndMooreGraphs section 3.4

### 3.4 Moore graphs of diameter two

Prove `isSRGWith_of_diam_eq_two`: a `k`-regular graph of diameter `2` with `mooreBound k 2 = 1 + k²`
vertices is strongly regular with parameters `(1 + k², k, 0, 1)` (Brouwer–Haemers, §12.7, p. 178,
and Theorem 9.1.5, p. 117, where Moore graphs of diameter two are identified with these strongly
regular graphs).

Route: by 3.3 the graph has no cycle of length `3` or `4`, so adjacent vertices have no common
neighbour and distinct nonadjacent vertices at most one; diameter `2` gives at least one.

**Checks.**
- The pentagon (`k = 2`) and the Petersen graph (`k = 3`) satisfy the hypotheses; the cycle on six
  vertices is `2`-regular of diameter `3`, and `K_(3,3)` is `3`-regular of diameter `2` with
  `6 < 10` vertices.
- `G.diam = 2` includes connectedness, since `SimpleGraph.diam` is `0` for a graph that is not
  connected.

*Needs:* 3.3; Mathlib `SimpleGraph.IsSRGWith`, `SimpleGraph.commonNeighbors`. (Proved here.)


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib

/-!
# Strongly regular and Moore graphs: target signatures

**This file is not the roadmap.** The roadmap is `README.md`. This file states the roadmap's
headline theorems against the pinned Mathlib and Tau Ceti, each with `sorry`, together with the
few definitions they need; every definition has a real body. Every headline theorem of the README
is statable at the pins and is stated here. The README's remaining targets, API lists and Checks
are not restated.

Graphs are Mathlib's `SimpleGraph V` on a `Fintype` with decidable equality and decidable
adjacency. Strong regularity is Mathlib's `SimpleGraph.IsSRGWith n k ℓ μ`, which the complete
graph satisfies for every `μ` and the graph without edges for every `ℓ`; the spectral statements
therefore assume `G ≠ ⊤` and `0 < μ`. Eigenvalues are those of the real adjacency matrix
`G.adjMatrix ℝ`, and the multiplicity of an eigenvalue is the dimension of its eigenspace. The
diameter is Mathlib's `SimpleGraph.diam`, which is `0` for a graph that is not connected, and the
girth enters through Mathlib's `SimpleGraph.egirth`, which is `⊤` for a graph without cycles.
-/

noncomputable section

open SimpleGraph Finset

namespace TauCetiRoadmap.StronglyRegularAndMooreGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Layer 1: the spectrum of a strongly regular graph -/

/-- 1.2 The discriminant `(ℓ − μ)² + 4(k − μ)` of the quadratic `x² − (ℓ − μ)x − (k − μ)` whose
roots are the eigenvalues of a strongly regular graph other than its degree. -/
def srgDiscriminant (k ℓ μ : ℕ) : ℝ :=
  ((ℓ : ℝ) - μ) ^ 2 + 4 * ((k : ℝ) - μ)

/-- 1.2 The larger root `r = ((ℓ − μ) + √Δ) / 2` of `x² − (ℓ − μ)x − (k − μ)`. -/
def srgEigenvalueR (k ℓ μ : ℕ) : ℝ :=
  (((ℓ : ℝ) - μ) + Real.sqrt (srgDiscriminant k ℓ μ)) / 2

/-- 1.2 The smaller root `s = ((ℓ − μ) − √Δ) / 2` of `x² − (ℓ − μ)x − (k − μ)`. -/
def srgEigenvalueS (k ℓ μ : ℕ) : ℝ :=
  (((ℓ : ℝ) - μ) - Real.sqrt (srgDiscriminant k ℓ μ)) / 2

/-- 1.3 The multiplicity of `θ` as an eigenvalue of the real adjacency matrix of `G`: the
dimension of the eigenspace of `θ`, which is `0` when `θ` is not an eigenvalue. -/
```

# Suggested.lean (lines 125-141)

```lean
/-- 3.3 The graphs attaining the Moore bound. A connected finite graph of diameter `D ≥ 1` whose
degrees are at most `k` has exactly `mooreBound k D` vertices if and only if it is `k`-regular and
has no cycle of length at most `2D`. -/
theorem card_eq_mooreBound_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k) (hD : 1 ≤ G.diam) :
    Fintype.card V = mooreBound k G.diam ↔
      G.IsRegularOfDegree k ∧ ((2 * G.diam + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
  sorry

/-- 3.4 A `k`-regular graph of diameter two with `mooreBound k 2 = 1 + k²` vertices is strongly
regular with parameters `(1 + k², k, 0, 1)`. -/
theorem isSRGWith_of_diam_eq_two {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 2)
    (hcard : Fintype.card V = mooreBound k 2) :
    G.IsSRGWith (Fintype.card V) k 0 1 := by
  sorry

```
