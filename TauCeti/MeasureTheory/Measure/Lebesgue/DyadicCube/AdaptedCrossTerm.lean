/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.AdaptedPointwise
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Packing
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.CarlesonEmbedding

/-!
# The cross term in the adapted dyadic square function

For `b, f : (ι → ℝ) → ℂ` with `b` bounded almost everywhere, the cross term
`∑_k ∫⁻ ‖E_{k+1}(b f)‖ₑ ^ 2 ‖D_k b‖ₑ ^ 2` is controlled by the dyadic Carleson embedding,
applied to the weights `a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2`, which satisfy
the Carleson packing condition.

## Main results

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

/-- In dimension zero every dyadic difference vanishes. -/
private theorem dyadicDifference_eq_zero_of_isEmpty (hι : IsEmpty ι) (k : ℤ)
    (b : (ι → ℝ) → ℂ) : dyadicDifference k b = 0 := by
  funext x
  have hc : ∀ (k : ℤ) (m : ι → ℤ), dyadicCube k m = univ :=
    fun k m ↦ @dyadicCube_eq_univ ι hι k m
  simp only [dyadicDifference_def, dyadicExpectation_def, hc, Pi.zero_apply, sub_self]

/-- The packing bound, extended to all dyadic cubes contained in a given cube. Cubes of level
`j > K` contained in a cube of level `K` exist only in dimension zero, where every difference
vanishes. -/
/-- If a dyadic cube of level `j` is contained in a dyadic cube of level `K < j`, then the
dimension is zero. -/
private theorem isEmpty_of_dyadicCube_subset_of_lt {j K : ℤ} (hjK : K < j) {m m' : ι → ℤ}
    (h : dyadicCube j m ⊆ dyadicCube K m') : IsEmpty ι := by
  by_contra hι
  have hne : Nonempty ι := not_isEmpty_iff.1 hι
  have hvol := measure_mono (μ := volume) h
  rw [volume_dyadicCube, volume_dyadicCube] at hvol
  have hlt : (2 : ℝ) ^ K < 2 ^ j := zpow_lt_zpow_right₀ one_lt_two hjK
  have := pow_lt_pow_left₀ hlt (zpow_nonneg (by norm_num) K) (@Fintype.card_ne_zero ι _ hne)
  exact absurd hvol (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 this))

/-- The packing bound, extended to all dyadic cubes contained in a given cube. Cubes of level
`j > K` contained in a cube of level `K` exist only in dimension zero, where every difference
vanishes. -/
private theorem tsum_subset_dyadicCube_setLIntegral_enorm_dyadicDifference_sq_le
    {b : (ι → ℝ) → ℂ} (hb : AEStronglyMeasurable b volume) {M : ℝ}
    (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) (K : ℤ) (m₀ : ι → ℤ) :
    ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := by
  let F : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  -- Write both subtype sums as sums over all cubes, with the indicator of the index set.
  have hsub : ∀ P : ℤ × (ι → ℤ) → Prop,
      ∑' q : {q : ℤ × (ι → ℤ) // P q}, F q =
        ∑' q, {q : ℤ × (ι → ℤ) | P q}.indicator F q := fun P ↦
    ((Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).tsum_eq
      fun q : ↥{q : ℤ × (ι → ℤ) | P q} ↦ F q).symm.trans (tsum_subtype _ _)
  refine le_trans (le_of_eq ?_) (carleson_lintegral_enorm_dyadicDifference_sq hb hb_norm K m₀)
  rw [hsub, hsub]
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
      have hι : IsEmpty ι := isEmpty_of_dyadicCube_subset_of_lt (not_le.1 hle) hq
      have hdiff : dyadicDifference (q.1 - 1) b = 0 :=
        dyadicDifference_eq_zero_of_isEmpty hι (q.1 - 1) b
      simp [F, hdiff]
  · rw [indicator_of_notMem (show q ∉ {q : ℤ × (ι → ℤ) |
        q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} from fun h ↦ hq h.2),
      indicator_of_notMem (show q ∉ {q : ℤ × (ι → ℤ) |
        dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} from hq)]

/-- On each cube of level `k + 1`, `E_{k+1}(b f)` is the average of `b f` over that cube, so
the integral of `‖E_{k+1}(b f)‖ₑ ^ 2 ‖D_k b‖ₑ ^ 2` over the cube is that squared norm times
the weight `∫⁻ ‖D_k b‖ₑ ^ 2` of the cube. Summing over the cubes of the level gives the bound. -/
private theorem lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
    (b f : (ι → ℝ) → ℂ) (k : ℤ) :
    ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
        ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' m : ι → ℤ, (∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k b x‖ₑ ^ 2) *
        ‖⨍ y in dyadicCube (k + 1) m, b y * f y ∂volume‖ₑ ^ 2 := by
  rw [lintegral_eq_tsum_dyadicCube (k + 1)]
  refine tsum_le_tsum fun m ↦ le_of_eq ?_
  calc ∫⁻ x in dyadicCube (k + 1) m,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2
      = ∫⁻ x in dyadicCube (k + 1) m,
          ‖⨍ y in dyadicCube (k + 1) m, b y * f y ∂volume‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun (measurableSet_dyadicCube (k + 1) m) fun x hx ↦ ?_
        rw [dyadicExpectation_eq_setAverage hx]
    _ = ‖⨍ y in dyadicCube (k + 1) m, b y * f y ∂volume‖ₑ ^ 2 *
          ∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k b x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)
    _ = _ := mul_comm _ _

/-- **The cross term in the adapted dyadic square function.** Let `b : (ι → ℝ) → ℂ` be
almost everywhere strongly measurable with `‖b x‖ ≤ M` almost everywhere, and let
`f : (ι → ℝ) → ℂ`. Then
`∑' k, ∫⁻ x, ‖E_{k+1}(b f) x‖ₑ ^ 2 ‖D_k b x‖ₑ ^ 2 ≤ 4 M ^ 4 ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
    {b f : (ι → ℝ) → ℂ} (hb : AEStronglyMeasurable b volume)
    {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) :
    ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  -- The weights `a` satisfy the Carleson packing condition, so the `L²` embedding applies.
  have hcarleson : ∑' q : ℤ × (ι → ℤ),
      a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 :=
    tsum_mul_enorm_setAverage_sq_le (a := a) (A := ENNReal.ofReal M ^ 2)
      (fun k m ↦ tsum_subset_dyadicCube_setLIntegral_enorm_dyadicDifference_sq_le hb hb_norm k m)
    (fun x ↦ b x * f x)
  -- Split each level into its cubes, reindex `j = k + 1`, and combine the two sums.
  have hrewrite : ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' q : ℤ × (ι → ℤ),
        a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2 := by
    calc _ ≤ ∑' k : ℤ, ∑' m : ι → ℤ,
            a (k + 1, m) * ‖⨍ x in dyadicCube (k + 1) m, b x * f x ∂volume‖ₑ ^ 2 :=
          by
            refine tsum_le_tsum fun k ↦
              (lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le b f k).trans_eq
                (tsum_congr fun m ↦ ?_)
            simp [a]
      _ = ∑' j : ℤ, ∑' m : ι → ℤ,
            a (j, m) * ‖⨍ x in dyadicCube j m, b x * f x ∂volume‖ₑ ^ 2 :=
          (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦
            ∑' m : ι → ℤ,
              a (j, m) * ‖⨍ x in dyadicCube j m, b x * f x ∂volume‖ₑ ^ 2
      _ = ∑' q : ℤ × (ι → ℤ),
            a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2 :=
          (tsum_prod' (f := fun q : ℤ × (ι → ℤ) ↦
            a q * ‖⨍ x in dyadicCube q.1 q.2, b x * f x ∂volume‖ₑ ^ 2)).symm
  calc _ ≤ 4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 := hrewrite.trans hcarleson
    _ ≤ 4 * ENNReal.ofReal M ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2) :=
        mul_le_mul' le_rfl (lintegral_eNorm_mul_sq_le hb_norm)
    _ = 4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by ring

end TauCeti
