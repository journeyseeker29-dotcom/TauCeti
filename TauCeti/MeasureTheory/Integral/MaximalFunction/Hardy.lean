/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Real Hardy space maximal functions

On a real normed space `E` with a measure `μ`, this file defines the foundational maximal
functions for the real Hardy space `H¹(ℝⁿ)`:
* `TauCeti.schwartzUnitBall`: the unit ball `𝔉_N` of Schwartz functions of order `≤ N`;
* `TauCeti.smoothMaximalFunction`: `M_φ f x = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`;
* `TauCeti.nontangentialSmoothMaximalFunction`:
  `M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`;
* `TauCeti.grandMaximalFunction`: `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`,
along with their supremum characterization API and monotonicity in `α` and `N`.

## References
* E. M. Stein, *Harmonic Analysis*, Princeton Univ. Press, 1993, Chapter III, §1.1–1.2.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit ball `𝔉_N` of `𝓢(E, ℂ)` with `SchwartzMap.seminorm ℝ k m φ ≤ 1` for `k, m ≤ N`. -/
def schwartzUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) : Set 𝓢(E, ℂ) :=
  {φ | ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1}

/-- Membership in `schwartzUnitBall`. -/
@[simp]
theorem mem_schwartzUnitBall {N : ℕ} {φ : 𝓢(E, ℂ)} :
    φ ∈ schwartzUnitBall E N ↔ ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1 := Iff.rfl

variable [MeasurableSpace E] {μ : Measure E} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V]

/-- The **smooth maximal function** `M_φ f x = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ` for `φ : E → 𝕜`. -/
def smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → V) (x : E) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ‖(dilationKernel t.val φ ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ

/-- Definition of `smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : E → 𝕜) (f : E → V) (x : E) :
    smoothMaximalFunction μ φ f x =
      ⨆ t : {t : ℝ // 0 < t}, ‖(dilationKernel t.val φ ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := (rfl)

/-- Every admissible dilated convolution at `x` is bounded by `smoothMaximalFunction`. -/
theorem eNorm_convolution_dilationKernel_le_smoothMaximalFunction (φ : E → 𝕜) (f : E → V) {t : ℝ}
    (ht : 0 < t) (x : E) :
    ‖(dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤ smoothMaximalFunction μ φ f x :=
  le_iSup_of_le ⟨t, ht⟩ le_rfl

/-- Upper-bound characterization of `smoothMaximalFunction`. -/
theorem smoothMaximalFunction_le_iff {φ : E → 𝕜} {f : E → V} {x : E} {C : ℝ≥0∞} :
    smoothMaximalFunction μ φ f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ‖(dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤ C :=
  ⟨fun h _ ht => (eNorm_convolution_dilationKernel_le_smoothMaximalFunction φ f ht x).trans h,
    fun h => iSup_le fun t => h t.val t.property⟩

/-- The **nontangential smooth maximal function** of aperture `α` for `φ : E → 𝕜`:
`M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`. -/
def nontangentialSmoothMaximalFunction (μ : Measure E) (α : ℝ) (φ : E → 𝕜) (f : E → V) (x : E) :
    ℝ≥0∞ :=
  ⨆ (t : {t : ℝ // 0 < t}) (y : {y : E // dist y x < α * t.val}),
    ‖(dilationKernel t.val φ ⋆[lsmul 𝕜 𝕜, μ] f) y.val‖ₑ

/-- Definition of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_def (μ : Measure E) (α : ℝ) (φ : E → 𝕜) (f : E → V)
    (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x =
      ⨆ (t : {t : ℝ // 0 < t}) (y : {y : E // dist y x < α * t.val}),
        ‖(dilationKernel t.val φ ⋆[lsmul 𝕜 𝕜, μ] f) y.val‖ₑ := (rfl)

/-- Every admissible cone term is bounded by `nontangentialSmoothMaximalFunction`. -/
theorem eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction {α : ℝ} (φ : E → 𝕜)
    (f : E → V) {t : ℝ} (ht : 0 < t) {x y : E} (hy : dist y x < α * t) :
    ‖(dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤ nontangentialSmoothMaximalFunction μ α φ f x :=
  le_iSup₂_of_le ⟨t, ht⟩ ⟨y, hy⟩ le_rfl

/-- Upper-bound characterization of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_iff {α : ℝ} {φ : E → 𝕜} {f : E → V} {x : E}
    {C : ℝ≥0∞} :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < α * t →
        ‖(dilationKernel t φ ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤ C :=
  ⟨fun h _ ht _ hy =>
      (eNorm_convolution_dilationKernel_le_nontangentialSmoothMaximalFunction φ f ht hy).trans h,
    fun h => iSup₂_le fun t y => h t.val t.property y.val y.property⟩

/-- The radial smooth maximal function is bounded by the nontangential one for `α > 0`. -/
theorem smoothMaximalFunction_le_nontangentialSmoothMaximalFunction {α : ℝ} (hα : 0 < α)
    (φ : E → 𝕜) (f : E → V) (x : E) :
    smoothMaximalFunction μ φ f x ≤ nontangentialSmoothMaximalFunction μ α φ f x :=
  iSup_mono fun t => le_iSup_of_le ⟨x, by rw [dist_self]; exact mul_pos hα t.property⟩ le_rfl

/-- Monotonicity of `nontangentialSmoothMaximalFunction` in the aperture `α`. -/
theorem nontangentialSmoothMaximalFunction_mono {α β : ℝ} (hαβ : α ≤ β) (φ : E → 𝕜) (f : E → V)
    (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ nontangentialSmoothMaximalFunction μ β φ f x :=
  iSup_mono fun t => iSup_le fun y =>
    le_iSup_of_le ⟨y.val, y.property.trans_le (mul_le_mul_of_nonneg_right hαβ t.property.le)⟩ le_rfl
end

variable [NormedSpace ℂ V]

/-- The **grand maximal function** of order `N`: `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`. -/
def grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → V) (x : E) : ℝ≥0∞ :=
  ⨆ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x

/-- Definition of `grandMaximalFunction`. -/
theorem grandMaximalFunction_def (μ : Measure E) (N : ℕ) (f : E → V) (x : E) :
    grandMaximalFunction μ N f x =
      ⨆ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x := (rfl)

/-- The nontangential smooth maximal function of every normalized Schwartz kernel `φ ∈ 𝔉_N` is
bounded by `grandMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_grandMaximalFunction {N : ℕ} {φ : 𝓢(E, ℂ)}
    (hφ : φ ∈ schwartzUnitBall E N) (f : E → V) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤ grandMaximalFunction μ N f x :=
  le_biSup (fun ψ : 𝓢(E, ℂ) => nontangentialSmoothMaximalFunction μ 1 ψ f x) hφ

/-- Upper-bound characterization of `grandMaximalFunction`. -/
theorem grandMaximalFunction_le_iff {N : ℕ} {f : E → V} {x : E} {C : ℝ≥0∞} :
    grandMaximalFunction μ N f x ≤ C ↔
      ∀ φ ∈ schwartzUnitBall E N, nontangentialSmoothMaximalFunction μ 1 φ f x ≤ C :=
  ⟨fun h _ hφ => (nontangentialSmoothMaximalFunction_le_grandMaximalFunction hφ f x).trans h,
    fun h => iSup₂_le h⟩

/-- The grand maximal function is antitone in the Schwartz order `N`. -/
theorem grandMaximalFunction_anti {M N : ℕ} (hMN : M ≤ N) (f : E → V) (x : E) :
    grandMaximalFunction μ N f x ≤ grandMaximalFunction μ M f x :=
  biSup_mono fun _ hφ => mem_schwartzUnitBall.2 fun k hk m hm =>
    mem_schwartzUnitBall.1 hφ k (hk.trans hMN) m (hm.trans hMN)

end TauCeti
