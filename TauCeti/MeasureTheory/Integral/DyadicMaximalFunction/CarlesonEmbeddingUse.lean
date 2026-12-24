module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.CarlesonEmbedding
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Carleson

/-! Throwaway use test. -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TauCeti

#check @tsum_mul_setLAverage_enorm_rpow_le
#check @tsum_mul_enorm_setAverage_sq_le
#check @MeasureTheory.Measure.measure_biUnion_dyadicCarlesonBox_le

variable {ι : Type*} [Fintype ι]

/-- Second part of the adapted differences. -/
theorem use_adapted {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] {A : ℝ≥0∞} (h : ℤ → (ι → ℝ) → E')
    (hh : ∀ k m, ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube k m},
      ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖h q.val.1 x‖ₑ ^ 2 ≤ A * volume (dyadicCube k m))
    (g : (ι → ℝ) → E) :
    ∑' k, ∫⁻ x, ‖dyadicExpectation k g x‖ₑ ^ 2 * ‖h k x‖ₑ ^ 2 ≤ 4 * A * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  refine le_trans (le_of_eq ?_) (tsum_mul_enorm_setAverage_sq_le
    (a := fun q ↦ ∫⁻ x in dyadicCube q.1 q.2, ‖h q.1 x‖ₑ ^ 2) hh g)
  rw [tsum_prod (f := fun (k : ℤ) (m : ι → ℤ) ↦
    (∫⁻ x in dyadicCube k m, ‖h k x‖ₑ ^ 2) * ‖⨍ x in dyadicCube k m, g x‖ₑ ^ 2)]
  refine tsum_congr fun k ↦ ?_
  have hU : ⋃ m : ι → ℤ, dyadicCube k m = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨_, mem_dyadicCube_dyadicIndex k x⟩
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion (fun m ↦ measurableSet_dyadicCube k m)
    fun m m' hne ↦ disjoint_dyadicCube.2 hne]
  refine tsum_congr fun m ↦ ?_
  rw [setLIntegral_congr_fun (g := fun x ↦ ‖⨍ y in dyadicCube k m, g y‖ₑ ^ 2 * ‖h k x‖ₑ ^ 2)
    (measurableSet_dyadicCube k m) fun x hx ↦ by
      simp only [dyadicExpectation_eq_setAverage hx], mul_comm]
  exact lintegral_const_mul' _ _ (by finiteness)

/-- Extended nonnegative functions are a special case, and weights with one cube are allowed. -/
example (g : (ι → ℝ) → ℝ≥0∞) (k : ℤ) (m : ι → ℤ) :
    volume (dyadicCube k m) * (⨍⁻ x in dyadicCube k m, g x) ^ (3 : ℝ) ≤
      ENNReal.ofReal (3 / 2) ^ (3 : ℝ) * 1 * ∫⁻ x, g x ^ (3 : ℝ) := by
  classical
  have h := tsum_mul_setLAverage_enorm_rpow_le (A := 1) (p := 3)
    (a := Pi.single (k, m) (volume (dyadicCube k m))) (fun k' m' ↦ by
      rw [tsum_subtype, one_mul]
      refine (tsum_eq_single (k, m) fun q hq ↦ ?_).trans_le ?_
      · simp [indicator_apply, Pi.single_eq_of_ne hq]
      · rw [indicator_apply]
        split_ifs with h
        · rw [Pi.single_eq_same]; exact measure_mono h
        · exact zero_le) g (by norm_num)
  rw [tsum_eq_single (k, m) fun q hq ↦ by rw [Pi.single_eq_of_ne hq, zero_mul],
    Pi.single_eq_same] at h
  norm_num at h ⊢
  exact h

end TauCeti
