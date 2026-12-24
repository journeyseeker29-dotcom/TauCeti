/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.AdaptedPointwise
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Packing
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.CarlesonEmbedding
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The cross term in the adapted dyadic square function

For `b, f : (ι → ℝ) → ℂ` with `b` bounded almost everywhere, the cross term
`∑_k ∫⁻ ‖E_{k+1}(b f)‖ₑ ^ 2 ‖D_k b‖ₑ ^ 2` is controlled by the dyadic Carleson embedding,
applied to the weights `a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2`, which satisfy
the Carleson packing condition.

## Main results

* `TauCeti.tsum_lintegral_enorm_dyadicDifference_sq_le`: global `L²` orthogonality of the dyadic
  differences, in integral form.
* `TauCeti.tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le`: the bound
  `4 M ^ 4 ∫⁻ ‖f‖ₑ ^ 2` for the cross term.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The integral of a nonnegative function is the sum of its integrals over the dyadic cubes of
any level. -/
private theorem lintegral_eq_tsum_dyadicCube (k : ℤ) (g : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, g x = ∑' m : ι → ℤ, ∫⁻ x in dyadicCube k m, g x := by
  have huniv : (univ : Set (ι → ℝ)) = ⋃ m : ι → ℤ, dyadicCube k m := by
    ext x; simp only [mem_univ, mem_iUnion, true_iff]; exact ⟨_, mem_dyadicCube_dyadicIndex _ x⟩
  have hdisj : Pairwise fun m₁ m₂ : ι → ℤ ↦
      Disjoint (dyadicCube k m₁) (dyadicCube k m₂) :=
    fun _ _ hne ↦ disjoint_dyadicCube.2 hne
  rw [← setLIntegral_univ, huniv, lintegral_iUnion (fun m ↦ measurableSet_dyadicCube k m) hdisj]

/-- **Global `L²` orthogonality of dyadic differences**, in integral form. -/
theorem tsum_lintegral_enorm_dyadicDifference_sq_le {f : (ι → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  calc ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2
      = ∑' k : ℤ, eLpNorm (dyadicDifference k f) 2 volume ^ 2 :=
        tsum_congr fun k ↦ (eLpNorm_two_sq_eq_lintegral
          (stronglyMeasurable_dyadicDifference k f).aestronglyMeasurable).symm
    _ ≤ eLpNorm f 2 volume ^ 2 := tsum_eLpNorm_dyadicDifference_sq_le f
    _ = ∫⁻ x, ‖f x‖ₑ ^ 2 := eLpNorm_two_sq_eq_lintegral hf

/-- The packing bound, extended to all dyadic cubes contained in a given cube. Cubes of level
`j > K` contained in a cube of level `K` exist only in dimension zero, where every difference
vanishes. -/
private theorem sum_subset_dyadicCube_le_of_carleson {b : (ι → ℝ) → ℂ}
    (hb : AEStronglyMeasurable b volume) {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    (K : ℤ) (m₀ : ι → ℤ) :
    ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := by
  refine le_trans (le_of_eq ?_) (carleson_lintegral_enorm_dyadicDifference_sq hb hb_norm K m₀)
  erw [(tsum_subtype (f := fun q : ℤ × (ι → ℤ) ↦
      ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2)
      {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀}),
    (tsum_subtype (f := fun q : ℤ × (ι → ℤ) ↦
      ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2)
      {q : ℤ × (ι → ℤ) | q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀})]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : dyadicCube q.1 q.2 ⊆ dyadicCube K m₀
  · have hmem : q ∈ {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} := hq
    by_cases hle : q.1 ≤ K
    · rw [indicator_of_mem (show q ∈ {q : ℤ × (ι → ℤ) |
          q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} from ⟨hle, hq⟩),
        indicator_of_mem hmem]
    · rw [indicator_of_notMem (show q ∉ {q : ℤ × (ι → ℤ) |
          q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} from fun h ↦ hle h.1),
        indicator_of_mem hmem]
      have hKj : K < q.1 := not_le.1 hle
      have hι : IsEmpty ι := by
        by_contra hι
        have hne : Nonempty ι := not_isEmpty_iff.1 hι
        have hvol := measure_mono (μ := volume) hq
        rw [volume_dyadicCube, volume_dyadicCube] at hvol
        have hlt : (2 : ℝ) ^ K < 2 ^ q.1 := zpow_lt_zpow_right₀ one_lt_two hKj
        have := pow_lt_pow_left₀ hlt (zpow_nonneg (by norm_num) K) (@Fintype.card_ne_zero ι _ hne)
        exact absurd hvol (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 this))
      have hdiff : dyadicDifference (q.1 - 1) b = 0 := by
        have := hι
        funext x
        have hc : ∀ (k : ℤ) (m : ι → ℤ), dyadicCube k m = univ :=
          fun k m ↦ @dyadicCube_eq_univ ι _ hι k m
        simp only [dyadicDifference_def, dyadicExpectation_def, hc, Pi.zero_apply, sub_self]
      simp [hdiff]
  · rw [indicator_of_notMem (show q ∉ {q : ℤ × (ι → ℤ) |
        q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} from fun h ↦ hq h.2),
      indicator_of_notMem (show q ∉ {q : ℤ × (ι → ℤ) |
        dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} from hq)]

/-- **Carleson-embedding bound for the cross term**
`∑_k ∫⁻ ‖E_{k+1}(b f)‖ₑ ^ 2 ‖D_k b‖ₑ ^ 2`. -/
theorem tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
    {b f : (ι → ℝ) → ℂ} (hb_loc : LocallyIntegrable b volume)
    (hbf_loc : LocallyIntegrable (fun y ↦ b y * f y) volume)
    {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) :
    ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  have hcarleson : ∑' q : ℤ × (ι → ℤ),
      a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2 ≤
      4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 := by
    have h := tsum_mul_setLAverage_enorm_rpow_le (a := a) (A := ENNReal.ofReal M ^ 2)
      (fun k m ↦
        sum_subset_dyadicCube_le_of_carleson hb_loc.aestronglyMeasurable hb_norm k m)
      (fun x ↦ b x * f x) one_lt_two
    have hc : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by
      rw [ENNReal.rpow_two]; norm_num
    simpa only [hc, ENNReal.rpow_two] using h
  have hlevel (k : ℤ) : ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' m : ι → ℤ, a (k + 1, m) *
        (⨍⁻ x in dyadicCube (k + 1) m, ‖b x * f x‖ₑ ∂volume) ^ 2 := by
    rw [lintegral_eq_tsum_dyadicCube (k + 1)]
    refine tsum_le_tsum fun m ↦ ?_
    have hfin : ⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume ≠ ∞ := by
      rw [setLAverage_eq]
      exact ENNReal.div_ne_top
        ((hbf_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
          (dyadicCube_subset_closedBall (k + 1) m)).2.ne (volume_dyadicCube_pos _ _).ne'
    calc ∫⁻ x in dyadicCube (k + 1) m,
          ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2
        ≤ ∫⁻ x in dyadicCube (k + 1) m,
            (⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume) ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2 := by
          refine setLIntegral_mono' (measurableSet_dyadicCube (k + 1) m) fun x hx ↦ ?_
          exact mul_le_mul'
            (pow_le_pow_left₀ (by positivity)
              (enorm_dyadicExpectation_le_setLAverage (k + 1) _ hx) 2) le_rfl
      _ = (⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume) ^ 2 * a (k + 1, m) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hfin)]; simp [a]
      _ = a (k + 1, m) * (⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume) ^ 2 :=
          mul_comm _ _
  have hrewrite : ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' q : ℤ × (ι → ℤ),
        a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2 := by
    calc _ ≤ ∑' k : ℤ, ∑' m : ι → ℤ,
            a (k + 1, m) * (⨍⁻ x in dyadicCube (k + 1) m, ‖b x * f x‖ₑ ∂volume) ^ 2 :=
          tsum_le_tsum hlevel
      _ = ∑' j : ℤ, ∑' m : ι → ℤ,
            a (j, m) * (⨍⁻ x in dyadicCube j m, ‖b x * f x‖ₑ ∂volume) ^ 2 :=
          (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦
            ∑' m : ι → ℤ,
              a (j, m) * (⨍⁻ x in dyadicCube j m, ‖b x * f x‖ₑ ∂volume) ^ 2
      _ = ∑' q : ℤ × (ι → ℤ),
            a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2 :=
          (tsum_prod' (f := fun q : ℤ × (ι → ℤ) ↦
            a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2)).symm
  calc _ ≤ 4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 := hrewrite.trans hcarleson
    _ ≤ 4 * ENNReal.ofReal M ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2) :=
        mul_le_mul' le_rfl (lintegral_eNorm_mul_sq_le hb_norm)
    _ = 4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by ring

end TauCeti
