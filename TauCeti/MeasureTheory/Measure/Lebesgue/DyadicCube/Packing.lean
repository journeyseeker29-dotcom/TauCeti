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

Let `D_k b = E_k b - E_{k+1} b` be the dyadic differences (`TauCeti.dyadicDifference`) of a
function `b` on `ℝⁿ = ι → ℝ`. If `‖b‖ ≤ M` almost everywhere on a dyadic cube `Q`, the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2` of the dyadic cubes contained in `Q`
satisfy the dyadic Carleson packing condition with constant `M ^ 2`.

## Main results

* `TauCeti.tsum_setLIntegral_enorm_dyadicDifference_sq_le`: the squared `L²` norms of the
  differences `D_k f`, `k < K`, over a cube of level `K` sum to at most the squared `L²` norm of
  `f` over that cube.
* `TauCeti.tsum_setLIntegral_enorm_dyadicDifference_sq_le_mul_volume_of_norm_le`: the packing
  condition for the weights above.
## Reference
* P. Auscher, P. Tchamitchian, Astérisque 249 (1998), *Square root problem for divergence
  operators*.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Cube-local orthogonality of dyadic differences.** For `f` almost everywhere strongly
measurable on the cube `Q = dyadicCube K m`, the squared `L²(Q)` norms of the differences
`D_k f`, `k < K`, sum to at most `∫⁻ x in Q, ‖f x‖ₑ ^ 2`. -/
theorem tsum_setLIntegral_enorm_dyadicDifference_sq_le (K : ℤ) (m : ι → ℤ) {f : (ι → ℝ) → E}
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

omit E [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The integral of an `ℝ≥0∞`-valued function over a dyadic cube of level `K` is the sum of its
integrals over the dyadic cubes of a finer level `j ≤ K` contained in it. -/
theorem setLIntegral_dyadicCube_eq_tsum_dyadicCube_subset {j K : ℤ} (hjK : j ≤ K)
    (m : ι → ℤ) (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x in dyadicCube K m, f x =
      ∑' m' : {m' : ι → ℤ // dyadicCube j m' ⊆ dyadicCube K m},
        ∫⁻ x in dyadicCube j m', f x := by
  rw [dyadicCube_eq_biUnion_dyadicCube_subset hjK m, biUnion_eq_iUnion]
  exact lintegral_iUnion (s := fun m' : {m' : ι → ℤ // dyadicCube j m' ⊆ dyadicCube K m} ↦
    dyadicCube j m') (fun _ ↦ measurableSet_dyadicCube _ _)
    fun _ _ hne ↦ disjoint_dyadicCube.2 fun h ↦ hne (Subtype.val_injective h)

/-- **Carleson packing of `|D_k b|²`.** If `b` is almost everywhere strongly measurable on the
cube `Q = dyadicCube K m₀` and `‖b x‖ ≤ M` for almost every `x ∈ Q`, then the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2` satisfy
`∑ a(j, m) ≤ M ^ 2 |Q|`, the sum being over the dyadic cubes `dyadicCube j m ⊆ Q` of levels
`j ≤ K`. -/
theorem tsum_setLIntegral_enorm_dyadicDifference_sq_le_mul_volume_of_norm_le
    {b : (ι → ℝ) → E} (K : ℤ) (m₀ : ι → ℤ)
    (hb : AEStronglyMeasurable b (volume.restrict (dyadicCube K m₀))) {M : ℝ}
    (hb_norm : ∀ᵐ x ∂volume.restrict (dyadicCube K m₀), ‖b x‖ ≤ M) :
    ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := by
  let e : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} ≃
      Σ k : Iio K, {m : ι → ℤ // dyadicCube (k.val + 1) m ⊆ dyadicCube K m₀} :=
    { toFun := fun q ↦ ⟨⟨q.val.1 - 1, by simpa using q.property.1⟩, ⟨q.val.2, by
        simpa [sub_add_cancel] using q.property.2⟩⟩
      invFun := fun ⟨k, m⟩ ↦ ⟨(k.val + 1, m.val), by
        simpa using Int.add_one_le_iff.2 k.property, m.property⟩
      left_inv := fun ⟨⟨j, m⟩, hj, hm⟩ ↦ by simp [sub_add_cancel]
      right_inv := fun _ ↦ Sigma.subtype_ext (by simp) rfl }
  have hgroup : ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
      ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 =
        ∑' k : Iio K, ∫⁻ x in dyadicCube K m₀, ‖dyadicDifference k.val b x‖ₑ ^ 2 := by
    have h0 : ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
          ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 =
        ∑' q, ∫⁻ x in dyadicCube ((e q).1.val + 1) (e q).2.val,
          ‖dyadicDifference (e q).1.val b x‖ₑ ^ 2 :=
      tsum_congr fun q ↦ by simp [e, sub_add_cancel]
    rw [h0, e.tsum_eq (fun p ↦ ∫⁻ x in dyadicCube (p.1.val + 1) p.2.val,
      ‖dyadicDifference p.1.val b x‖ₑ ^ 2), tsum_sigma']
    refine tsum_congr fun k ↦ ?_
    rw [setLIntegral_dyadicCube_eq_tsum_dyadicCube_subset (Int.add_one_le_iff.2 k.property) m₀]
  rw [hgroup]
  refine (tsum_setLIntegral_enorm_dyadicDifference_sq_le K m₀ hb).trans ?_
  calc ∫⁻ x in dyadicCube K m₀, ‖b x‖ₑ ^ 2
      ≤ ∫⁻ _ in dyadicCube K m₀, ENNReal.ofReal M ^ 2 := by
        refine setLIntegral_mono_ae' (measurableSet_dyadicCube K m₀) ?_
        filter_upwards [(ae_restrict_iff' (measurableSet_dyadicCube K m₀)).1 hb_norm]
          with x hx hxQ
        exact pow_le_pow_left₀ (by positivity)
          (ofReal_norm (b x) ▸ ENNReal.ofReal_le_ofReal (hx hxQ)) 2
    _ = ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := setLIntegral_const _ _
end TauCeti
