/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompensatedCompactness.DivCurl
public import TauCeti.Analysis.PDE.CompensatedCompactness.Jacobian
import TauCeti.Analysis.Calculus.Gradient

/-! # Use test (throwaway) -/

public section

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace TauCeti

/-- `q = n`: the cofactor rows lie in the conjugate space. -/
theorem useTest_memLp {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp (fderiv ℝ u) n) (i : Fin n) :
    MemLp (fderivCofactorRow u i) (n / (n - 1 : ℕ)) :=
  (eLpNorm_fderivCofactorRow_le u i n volume).trans_lt (ENNReal.pow_lt_top hu)

/-- The Jacobian estimate for `C²` maps. -/
theorem useTest_jacobian {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, ∀ ⦃u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)⦄
      ⦃φ : EuclideanSpace ℝ (Fin n) → ℝ⦄ ⦃M : ℝ⦄, ContDiff ℝ 2 u → ContDiff ℝ 1 φ →
      tsupport φ ⊆ ball 0 1 → (∀ y, ‖∇ φ y‖ ≤ M) →
        ∫⁻ x, smoothMaximalFunction volume φ (fun y ↦ (fderiv ℝ u y).det) x ≤
          C * ENNReal.ofReal M * eLpNorm (fderiv ℝ u) n volume ^ n := by
  have hn1 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsum : ((n - 1 : ℕ) : ℝ≥0∞) + 1 = n := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  have : ENNReal.HolderConjugate ((n : ℝ≥0∞) / (n - 1 : ℕ)) n := by
    rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl hn1),
      ← one_div, ← ENNReal.add_div, hsum,
      ENNReal.div_self hn0 (ENNReal.natCast_ne_top _)]
  obtain ⟨C, hC⟩ := exists_forall_lintegral_smoothMaximalFunction_inner_gradient_le
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (by simpa using hn)
    (p := (n : ℝ≥0∞) / (n - 1 : ℕ)) (q := n)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn1) (ENNReal.natCast_ne_top _)
  refine ⟨C, fun u φ M hu hφ hsupp hM ↦ ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  simp only [det_fderiv_eq_inner_fderivCofactorRow_gradient u i]
  refine (hC (hu.contDiffOn.isSolenoidalOn_fderivCofactorRow i)
    ((contDiff_euclidean.1 hu i).of_le (by norm_num)) hφ hsupp hM).trans ?_
  calc _ ≤ C * ENNReal.ofReal M * eLpNorm (fderiv ℝ u) n volume ^ (n - 1) *
        eLpNorm (fderiv ℝ u) n volume := by
        gcongr
        · exact eLpNorm_fderivCofactorRow_le u i n volume
        · exact eLpNorm_gradient_piLp_apply_le_eLpNorm_fderiv
            (.of_forall fun x ↦ (hu.differentiable two_ne_zero) x) n i
    _ = _ := by rw [mul_assoc _ (_ ^ _), ← pow_succ, Nat.sub_add_cancel (by omega)]

/-- The div-curl lemma with `p = q = 2`. -/
theorem useTest_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] (hn : 2 ≤ Module.finrank ℝ E) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    {V : E → E} (hV : IsSolenoidalOn volume ⊤ V) (hV2 : MemLp V 2) {π : E → ℝ}
    (hπ : ContDiff ℝ 1 π) (hπ2 : MemLp (∇ π) 2) :
    ∫⁻ x, smoothMaximalFunction volume φ (fun y ↦ ⟪V y, ∇ π y⟫) x < ∞ := by
  obtain ⟨C, hC⟩ := exists_forall_lintegral_smoothMaximalFunction_inner_gradient_le
    (volume : Measure E) hn (p := 2) (q := 2) (by simp) (by simp)
  exact (hC hV hπ hφ hc hM).trans_lt (by finiteness [show eLpNorm V 2 volume ≠ ∞ from hV2.ne, show eLpNorm (∇ π) 2 volume ≠ ∞ from hπ2.ne])

end TauCeti
