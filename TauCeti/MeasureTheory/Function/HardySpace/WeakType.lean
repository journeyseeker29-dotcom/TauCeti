/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.AtomicNorm
public import TauCeti.MeasureTheory.Function.AEEqOfSuperlevel
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Operators of weak type `(1, 1)` bounded on atoms are bounded on the atomic Hardy space

Let `T` send functions `X → 𝕜` to functions `X → F`, be additive and homogeneous almost
everywhere on integrable functions, and satisfy a weak-type `(1, 1)` bound with finite constant
`C₁`. If `‖T a‖₁ ≤ C_at` for every `(1, q)`-atom `a`, then
`‖T f‖₁ ≤ C_at * eAtomicNorm f q μ` for every `f` with finite atomic norm
(`TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`). This is the passage from atoms to `H¹_q`
in Coifman and Weiss (1977).

For a representation `f = ∑ c n • a n` with summable coefficients, the partial sums converge to
`f` in `L¹`, so their images converge to `T f` in measure by the weak-type bound, while the
series `∑ T (c n • a n)` converges absolutely in `L¹`. The two limits agree almost everywhere.

## Main declarations

* `TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`: the bound
  `eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ` for `eAtomicNorm f q μ ≠ ∞`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {X 𝕜 F : Type*} [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {q : ℝ≥0∞}

/-- The partial sums of a series of integrable functions converge to its pointwise sum in `L¹`
when the integrals of the norms are summable. -/
private theorem tendsto_lintegral_enorm_sum_range_sub {u : ℕ → X → 𝕜} {f : X → 𝕜}
    (hu : ∀ n, Integrable (u n) μ) (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ u n x) (f x))
    (hfin : ∑' n, ∫⁻ x, ‖u n x‖ₑ ∂μ ≠ ∞) :
    Tendsto (fun N ↦ ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (u n) μ := (hu n).aestronglyMeasurable
  have htail : Tendsto (fun N ↦ ∑' n, ∫⁻ x, ‖u (n + N) x‖ₑ ∂μ) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add _ hfin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    fun N ↦ ?_
  have hae : ∀ᵐ x ∂μ, HasSum (fun n ↦ u (n + N) x) (f x - ∑ n ∈ Finset.range N, u n x) := by
    filter_upwards [hsum] with x hx
    refine (hasSum_nat_add_iff (f := fun n ↦ u n x)
      (g := f x - ∑ n ∈ Finset.range N, u n x) N).2 ?_
    rwa [sub_add_cancel]
  calc ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - f x‖ₑ ∂μ
      = ∫⁻ x, ‖f x - ∑ n ∈ Finset.range N, u n x‖ₑ ∂μ := by
        simp_rw [eNorm_sub_rev]
    _ ≤ ∑' n, ∫⁻ x, ‖u (n + N) x‖ₑ ∂μ :=
        lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum (fun n ↦ hmeas (n + N)) hae


section WeakTypeExtension

variable {X 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {μ : Measure X} {q : ℝ≥0∞}
  {T : (X → 𝕜) → X → F} {C₁ C_at : ℝ≥0∞}

omit [PseudoMetricSpace X] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F] in
/-- A weak-type `(1, 1)` bound forces `T f =ᵐ[μ] 0` whenever `f =ᵐ[μ] 0`. -/
private theorem ae_eq_zero_of_weakType_bound
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {f : X → 𝕜} (hfae : f =ᵐ[μ] 0) : T f =ᵐ[μ] 0 :=
  ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral (A := C₁) (f := f)
    (fun t _ ↦ hweak f ((integrable_zero _ _ _).congr hfae.symm) t) hfae

omit [PseudoMetricSpace X] [NormedSpace ℝ F] [CompleteSpace F] in
/-- The images of the partial sums converge to `T f` in measure under the weak-type bound. -/
private theorem tendstoInMeasure_partial_sum
    (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : 𝕜) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {u : ℕ → X → 𝕜} {f : X → 𝕜} (hu : ∀ n, Integrable (u n) μ) (hf : Integrable f μ)
    (hL1 : Tendsto (fun N ↦ ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - f x‖ₑ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun N ↦ T (∑ n ∈ Finset.range N, u n)) atTop (T f) := by
  set s : ℕ → X → 𝕜 := fun N ↦ ∑ n ∈ Finset.range N, u n
  have hs : ∀ N, Integrable (s N) μ := fun N ↦
    (integrable_finsetSum _ fun n _ ↦ hu n).congr
      (Eventually.of_forall fun _ ↦ (Finset.sum_apply _ _ _).symm)
  have hneg : ∀ g, Integrable g μ → T (-g) =ᵐ[μ] -T g := fun g hg ↦ by
    simpa [neg_one_smul] using hsmul (-1 : 𝕜) g hg
  have hdiff : ∀ N, T (s N - f) =ᵐ[μ] T (s N) - T f := fun N ↦ by
    rw [sub_eq_add_neg]
    filter_upwards [hadd (s N) (-f) (hs N) hf.neg, hneg f hf] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hεtop
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hbound : ∀ N, μ {x | ε ≤ ‖T (s N) x - T f x‖ₑ} ≤
      ((ε / 2)⁻¹ * C₁) * ∫⁻ x, ‖(s N - f) x‖ₑ ∂μ := fun N ↦ by
    have h1 : μ {x | ε ≤ ‖T (s N) x - T f x‖ₑ} ≤ μ {x | ε / 2 < ‖T (s N - f) x‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [hdiff N] with x hx hle
      rw [hx, Pi.sub_apply]
      exact (ENNReal.half_lt_self hε.ne' hεtop).trans_le hle
    refine h1.trans ?_
    rw [mul_assoc, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hε2.ne')
        (Or.inl (ENNReal.div_ne_top hεtop (by norm_num))), mul_comm]
    exact hweak (s N - f) ((hs N).sub hf) (ε / 2)
  have hmul : Tendsto (fun N ↦ ((ε / 2)⁻¹ * C₁) * ∫⁻ x, ‖(s N - f) x‖ₑ ∂μ) atTop (𝓝 0) := by
    simp only [s, Pi.sub_apply, Finset.sum_apply]
    simpa using ENNReal.Tendsto.const_mul hL1
      (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε2.ne') hC₁))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le) hbound

end WeakTypeExtension


section AtomicBound

variable {X 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {μ : Measure X} {q : ℝ≥0∞}
  {T : (X → 𝕜) → X → F} {C₁ C_at : ℝ≥0∞}

omit [NormedSpace ℝ F] in
/-- The bound for one representation `f = ∑ c n • a n` with summable coefficients. -/
private theorem eLpNorm_one_le_of_representation
    (hC₁ : C₁ ≠ ∞) (hCat : C_at ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : 𝕜) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → 𝕜} {c : ℕ → 𝕜} {a : ℕ → X → 𝕜} (ha : ∀ n, IsHardyAtom (a n) q μ)
    (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) (hfin : ∑' n, ‖c n‖ₑ ≠ ∞) :
    eLpNorm (T f) 1 μ ≤ C_at * ∑' n, ‖c n‖ₑ := by
  set u : ℕ → X → 𝕜 := fun n x ↦ c n * a n x
  have hu : ∀ n, Integrable (u n) μ := fun n ↦ (ha n).integrable.const_mul (c n)
  have hs : ∀ N, Integrable (∑ n ∈ Finset.range N, u n) μ :=
    fun N ↦ (integrable_finsetSum _ fun n _ ↦ hu n).congr (Eventually.of_forall fun _ ↦
      (Finset.sum_apply _ _ _).symm)
  have huint : ∀ n, ∫⁻ x, ‖u n x‖ₑ ∂μ ≤ ‖c n‖ₑ := fun n ↦ by
    simp only [u, eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top,
      ← eLpNorm_one_eq_lintegral_eNorm (ha n).aestronglyMeasurable]
    exact mul_le_of_le_one_right' (ha n).eLpNorm_one_le_one
  have husum : ∑' n, ∫⁻ x, ‖u n x‖ₑ ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (tsum_le_tsum huint)
  have hmeasu : ∀ n, AEStronglyMeasurable (u n) μ := fun n ↦ (hu n).aestronglyMeasurable
  have hfint : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top husum (lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum hmeasu hsum)
  have hf : Integrable f μ :=
    ⟨aestronglyMeasurable_of_ae_hasSum hmeasu hsum, lt_top_iff_ne_top.2 hfint⟩
  -- The images of the terms.
  have hTu : ∀ n, eLpNorm (T (u n)) 1 μ ≤ C_at * ‖c n‖ₑ := fun n ↦ by
    have h1 : T (u n) =ᵐ[μ] c n • T (a n) := hsmul (c n) (a n) (ha n).integrable
    rw [eLpNorm_congr_ae h1, eLpNorm_const_smul, mul_comm]
    exact mul_le_mul_left (hatom _ (ha n)) _
  have hTu_int : ∀ n, Integrable (T (u n)) μ := fun n ↦
    memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2 <|
      (hTu n).trans_lt (ENNReal.mul_lt_top hCat.lt_top eNorm_lt_top)
  set v : ℕ → Lp F 1 μ := fun n ↦ (hTu_int n).toL1 _
  have hv : ∀ n, ‖v n‖ₑ ≤ C_at * ‖c n‖ₑ := fun n ↦ by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hTu_int n).coeFn_toL1]
    exact hTu n
  have hvsum : Summable v := Summable.of_eNorm <|
    (((tsum_le_tsum hv).trans_eq ENNReal.tsum_mul_left).trans_lt
      (ENNReal.mul_lt_top hCat.lt_top hfin.lt_top)).ne
  -- Partial sums of the images.
  have hTs : ∀ N, T (∑ n ∈ Finset.range N, u n) =ᵐ[μ] ⇑(∑ n ∈ Finset.range N, v n) := by
    intro N
    induction N with
    | zero =>
      have h0 : T 0 =ᵐ[μ] 0 := by simpa using hsmul 0 (0 : X → 𝕜) (integrable_zero _ _ _)
      simpa using h0.trans (Lp.coeFn_zero F 1 μ).symm
    | succ N ih =>
      have hstep : T (∑ n ∈ Finset.range (N + 1), u n) =ᵐ[μ]
          T (∑ n ∈ Finset.range N, u n) + T (u N) := by
        rw [Finset.sum_range_succ]
        exact hadd _ _ (hs N) (hu N)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      filter_upwards [hstep, ih, (hTu_int N).coeFn_toL1,
        Lp.coeFn_add (∑ n ∈ Finset.range N, v n) (v N)] with x h1 h2 h3 h4
      rw [← Finset.sum_range_succ, h4, Pi.add_apply, h1, Pi.add_apply, h2, h3]
  have hL1 := tendsto_lintegral_enorm_sum_range_sub (f := f) hu hsum husum
  have hTIM := tendstoInMeasure_partial_sum hC₁ hadd hsmul hweak hu hf hL1
  have hTIM2 : TendstoInMeasure μ (fun N ↦ T (∑ n ∈ Finset.range N, u n)) atTop (⇑(∑' n, v n)) := by
    rw [tendstoInMeasure_iff_eNorm] at ⊢
    have hLp := tendstoInMeasure_of_tendsto_Lp hvsum.hasSum.tendsto_sum_nat
    rw [tendstoInMeasure_iff_eNorm] at hLp
    intro ε hε hεtop
    refine (hLp ε hε hεtop).congr fun N ↦ measure_congr ?_
    filter_upwards [hTs N] with x hx
    exact ⟨fun h ↦ by rwa [hx], fun h ↦ by rwa [← hx]⟩
  have heq : T f =ᵐ[μ] ⇑(∑' n, v n) := tendstoInMeasure_ae_unique hTIM hTIM2
  rw [eLpNorm_congr_ae heq, ← Lp.eNorm_def]
  exact ((hvsum.hasSum.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl).trans
    (tsum_le_tsum hv)).trans_eq ENNReal.tsum_mul_left

omit [NormedSpace ℝ F] in
/-- **Operators of weak type `(1, 1)` bounded on atoms are bounded on `H¹_q`.** Let `T` send
functions `X → 𝕜` to functions `X → F`, be additive and homogeneous almost everywhere on
integrable functions, and satisfy a weak-type `(1, 1)` bound with finite constant `C₁`. If
`eLpNorm (T a) 1 μ ≤ C_at` for every `(1, q)`-atom `a`, then
`eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ` whenever `eAtomicNorm f q μ ≠ ∞`, for a complete
normed space `F`. -/
theorem eLpNorm_one_le_mul_eAtomicNorm_of_weakType
    (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : 𝕜) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → 𝕜} (hf : eAtomicNorm f q μ ≠ ∞) :
    eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ := by
  -- A representation with finite coefficient sum exists.
  obtain ⟨c₀, a₀, ha₀, hsum₀, hlt₀⟩ := eAtomicNorm_lt_iff.1 hf.lt_top
  by_cases hCat : C_at = ∞
  · by_cases hf0 : eAtomicNorm f q μ = 0
    · have hq : 1 ≤ q := by
        by_contra hq
        exact hf (by rw [eAtomicNorm_eq_top_of_lt_one (not_le.1 hq)])
      rw [hCat, eLpNorm_congr_ae (ae_eq_zero_of_weakType_bound hweak
        ((eAtomicNorm_eq_zero_iff hq).1 hf0)), eLpNorm_zero]
      exact zero_le
    · rw [hCat, ENNReal.top_mul hf0]
      exact le_top
  have hrep := fun {c : ℕ → 𝕜} {a : ℕ → X → 𝕜} (ha : ∀ n, IsHardyAtom (a n) q μ)
    (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) (hfin : ∑' n, ‖c n‖ₑ ≠ ∞) ↦
    eLpNorm_one_le_of_representation (T := T) hC₁ hCat hadd hsmul hweak hatom ha hsum hfin
  by_cases hCat0 : C_at = 0
  · rw [hCat0, zero_mul]
    exact (hrep ha₀ hsum₀ hlt₀.ne).trans (by rw [hCat0, zero_mul])
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat), le_eAtomicNorm_iff]
    intro c a ha hsum
    rw [ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat), mul_comm]
    by_cases hfin : ∑' n, ‖c n‖ₑ = ∞
    · rw [hfin, ENNReal.mul_top hCat0]
      exact le_top
    · exact hrep ha hsum hfin

end AtomicBound

end TauCeti
