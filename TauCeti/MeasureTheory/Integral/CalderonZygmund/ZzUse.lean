module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.DifferenceQuotient
public import TauCeti.Analysis.Complex.LipschitzCurve
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Contour.Cycle.Circle

/-! # Use test -/

public section

open Complex Set Metric TauCeti Contour
open scoped NNReal Real

#check @Contour.Cycle.integral_cauchyCurveKernel_smul
#check @exists_cycle_inv_smul_differenceQuotient_eq_integral
#check @LipschitzWith.exists_infDist_mul_sub_le_re

/-- The form with a circle, for functions holomorphic on a larger disc. -/
theorem use_circle {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) {R R' : ℝ} (hLR : (L : ℝ) < R)
    (hRR : R < R') {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 R')) (x y : ℝ) :
    (∮ ζ in C(0, R), cauchyCurveKernel (fun s ↦ ζ * s - h s) x y • F ζ) =
      (2 * π * I : ℂ) • ((x : ℂ) - y)⁻¹ • F ((h x - h y) / (x - y)) := by
  have hR : 0 < R := L.coe_nonneg.trans_lt hLR
  have hq : dist (((h x : ℂ) - h y) / (x - y)) 0 < R := by
    refine lt_of_le_of_lt ?_ hLR
    rw [dist_zero_right, ← ofReal_sub, ← ofReal_sub, ← ofReal_div, norm_real, Real.norm_eq_abs,
      abs_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) L.coe_nonneg (hh.dist_le_mul x y)
  have h := Contour.Cycle.integral_cauchyCurveKernel_smul (h := fun s ↦ (h s : ℂ)) isOpen_ball hF
    (Γ := circleCycle 0 R) (x := x) (y := y)
    ((Cycle.isIn_circleCycle_iff hR.le).2 (sphere_subset_ball hRR))
    (Cycle.isNullHomologous_iff.2 fun z hz ↦
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
        (hRR.trans_le (by simpa using hz)))
    (by rw [Cycle.trace_circleCycle, abs_of_pos hR]; exact hq.ne)
  rwa [Cycle.integral_circleCycle, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hq,
    mul_one] at h

/-- The next step: one contour and one `δ > 0` for all `L`-Lipschitz `h`, with the kernel
representation and curves that are accretive after a rotation, with constant `δ`. -/
theorem use_next {U : Set ℂ} (hU : IsOpen U) {L : ℝ≥0}
    (hLU : ofReal '' Icc (-(L : ℝ)) L ⊆ U) :
    ∃ (Γ : Cycle) (δ : ℝ), 0 < δ ∧ ∀ h : ℝ → ℝ, LipschitzWith L h →
      (∀ F : ℂ → ℂ, DifferentiableOn ℂ F U → ∀ x y : ℝ,
        ((x : ℂ) - y)⁻¹ • F ((h x - h y) / (x - y)) = (2 * π * I : ℂ)⁻¹ •
          Cycle.integral (fun ζ ↦ cauchyCurveKernel (fun s ↦ ζ * s - h s) x y • F ζ) Γ) ∧
      ∀ ζ ∈ Γ.trace, ∃ u : ℂ, ‖u‖ = 1 ∧
        (∀ ⦃x y : ℝ⦄, x ≤ y → δ * (y - x) ≤ (u * (ζ * y - h y) - u * (ζ * x - h x)).re) ∧
        ∀ x y : ℝ, ‖cauchyCurveKernel (fun s ↦ u * (ζ * s - h s)) x y‖ ≤ δ⁻¹ / dist x y := by
  obtain ⟨Γ, hΓ, hrep⟩ := exists_cycle_inv_smul_differenceQuotient_eq_integral (E := ℂ) hU hLU
  have hK : IsClosed (ofReal '' Icc (-(L : ℝ)) L) :=
    (isCompact_Icc.image continuous_ofReal).isClosed
  have hne : (ofReal '' Icc (-(L : ℝ)) L).Nonempty :=
    (nonempty_Icc.2 (neg_le_self L.coe_nonneg)).image ofReal
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ ζ ∈ Γ.trace, δ ≤ infDist ζ (ofReal '' Icc (-(L : ℝ)) L) := by
    rcases Γ.trace.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    obtain ⟨ζ₀, hζ₀, hmin⟩ := Γ.isCompact_trace.exists_isMinOn h0
      (continuous_infDist_pt (ofReal '' Icc (-(L : ℝ)) L)).continuousOn
    exact ⟨_, (hK.notMem_iff_infDist_pos hne).1 (Cycle.isIn_iff.1 hΓ hζ₀).2, hmin⟩
  refine ⟨Γ, δ, hδ, fun h hh ↦ ⟨fun F hF ↦ hrep F hF h hh, fun ζ hζ ↦ ?_⟩⟩
  obtain ⟨u, hu, hacc⟩ := hh.exists_infDist_mul_sub_le_re ζ
  have hacc' : ∀ ⦃x y : ℝ⦄, x ≤ y → δ * (y - x) ≤ (u * (ζ * y - h y) - u * (ζ * x - h x)).re :=
    fun x y hxy ↦ (mul_le_mul_of_nonneg_right (hle ζ hζ) (sub_nonneg.2 hxy)).trans (hacc hxy)
  exact ⟨u, hu, hacc', fun x y ↦ norm_cauchyCurveKernel_le hδ
    (mul_dist_le_norm_sub_of_accretive (z := fun s ↦ u * (ζ * s - h s)) hacc' x y)⟩
