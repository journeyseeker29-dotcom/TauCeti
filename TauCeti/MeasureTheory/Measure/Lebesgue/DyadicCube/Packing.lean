/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Parseval
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Carleson packing of the squared dyadic differences

Let `D_k b = E_k b - E_{k+1} b` be the dyadic differences (`TauCeti.dyadicDifference`) of an
almost everywhere strongly measurable function `b` on `ℝⁿ = ι → ℝ`. If `‖b‖ ≤ M` almost
everywhere, the weights `a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2` satisfy the
dyadic Carleson packing condition with constant `M ^ 2`.

## Main results

* `TauCeti.tsum_setLIntegral_enorm_dyadicDifference_sq_le`: the squared `L²` norms of the
  differences `D_k b`, `k < K`, over a cube of level `K` sum to at most the squared `L²` norm of
  `b` over that cube.
* `TauCeti.tsum_setLIntegral_enorm_dyadicDifference_sq_le_mul_volume`: the dyadic Carleson
  packing condition for the weights above.

## References

* P. Auscher and P. Tchamitchian, *Square root problem for divergence operators and related
  topics*, Astérisque 249 (1998).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Cube-local orthogonality of dyadic differences.** For `f` almost everywhere strongly
measurable on the cube `Q = dyadicCube K m`, the squared `L²(Q)` norms of
the differences `D_k f`, `k < K`, sum to at most `∫⁻ x in Q, ‖f x‖ₑ ^ 2`. -/
theorem tsum_setLIntegral_enorm_dyadicDifference_sq_le (K : ℤ) (m : ι → ℤ)
    {f : (ι → ℝ) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (dyadicCube K m))) :
    ∑' k : Iio K, ∫⁻ x in dyadicCube K m, ‖dyadicDifference k f x‖ₑ ^ 2 ≤
      ∫⁻ x in dyadicCube K m, ‖f x‖ₑ ^ 2 := by
  have hQ := measurableSet_dyadicCube K m
  set g := (dyadicCube K m).indicator f
  calc ∑' k : Iio K, ∫⁻ x in dyadicCube K m, ‖dyadicDifference k f x‖ₑ ^ 2
      ≤ ∑' k : Iio K, eLpNorm (dyadicDifference k g) 2 volume ^ 2 := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [eLpNorm_two_sq_eq_lintegral
          (stronglyMeasurable_dyadicDifference k.val g).aestronglyMeasurable,
          setLIntegral_congr_fun hQ fun x hx ↦ by
            rw [← dyadicDifference_indicator_dyadicCube k.property m f hx]]
        exact setLIntegral_le_lintegral _ _
    _ ≤ ∑' k : ℤ, eLpNorm (dyadicDifference k g) 2 volume ^ 2 :=
        tsum_comp_le_tsum_of_injective (f := fun k : Iio K ↦ (k : ℤ)) Subtype.val_injective
          fun k ↦ eLpNorm (dyadicDifference k g) 2 volume ^ 2
    _ ≤ eLpNorm g 2 volume ^ 2 := tsum_eLpNorm_dyadicDifference_sq_le g
    _ = ∫⁻ x in dyadicCube K m, ‖f x‖ₑ ^ 2 := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet,
          eLpNorm_two_sq_eq_lintegral hf]

/-- **Carleson packing of `|D_k b|²`.** If `b` is almost everywhere strongly measurable and
`‖b x‖ ≤ M` almost everywhere, then the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2` satisfy the dyadic Carleson packing
condition `∑ a(j, m) ≤ M ^ 2 |Q|`, the sum being over all dyadic cubes `dyadicCube j m ⊆ Q`,
for every cube `Q = dyadicCube K m₀`. -/
theorem tsum_setLIntegral_enorm_dyadicDifference_sq_le_mul_volume {b : (ι → ℝ) → E}
    (hb : AEStronglyMeasurable b volume) {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    (K : ℤ) (m₀ : ι → ℤ) :
    ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [dyadicDifference_eq_zero_of_isEmpty]
  have hgroup :
      ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
          ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 =
        ∑' k : Iio K, ∫⁻ x in dyadicCube K m₀, ‖dyadicDifference k.val b x‖ₑ ^ 2 := by
    rw [tsum_subtype, tsum_prod', ← (Equiv.addRight (1 : ℤ)).tsum_eq]
    have hsplit : ∀ k : ℤ,
        (∑' m : ι → ℤ, {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀}.indicator
          (fun q ↦ ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2)
          (k + 1, m)) =
        (Iio K).indicator
          (fun k ↦ ∫⁻ x in dyadicCube K m₀, ‖dyadicDifference k b x‖ₑ ^ 2) k := by
      intro k
      by_cases hk : k < K
      · rw [indicator_of_mem hk,
          setLIntegral_dyadicCube_eq_tsum (Int.add_one_le_iff.2 hk) m₀ _, tsum_subtype]
        refine tsum_congr fun m ↦ ?_
        by_cases hm : dyadicCube (k + 1) m ⊆ dyadicCube K m₀ <;> simp [hm]
      · rw [indicator_of_notMem hk]
        refine tsum_eq_zero fun m ↦ ?_
        have hnot : ¬ dyadicCube (k + 1) m ⊆ dyadicCube K m₀ :=
          fun h ↦ hk (Int.add_one_le_iff.1 (le_of_dyadicCube_subset h))
        simp [hnot]
    simp_rw [Equiv.addRight_apply, hsplit, ← tsum_subtype]
  rw [hgroup]
  refine (tsum_setLIntegral_enorm_dyadicDifference_sq_le K m₀ hb.restrict).trans ?_
  calc ∫⁻ x in dyadicCube K m₀, ‖b x‖ₑ ^ 2
      ≤ ∫⁻ _ in dyadicCube K m₀, ENNReal.ofReal M ^ 2 := by
        refine setLIntegral_mono_ae' (measurableSet_dyadicCube K m₀) ?_
        filter_upwards [hb_norm] with x hx _
        exact pow_le_pow_left₀ (by positivity)
          (ofReal_norm (b x) ▸ ENNReal.ofReal_le_ofReal hx) 2
    _ = ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := setLIntegral_const _ _

end TauCeti
