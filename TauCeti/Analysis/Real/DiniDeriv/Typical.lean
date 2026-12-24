/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Real.DiniDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dini derivatives of typical continuous functions

The Banach–Mazurkiewicz theorem: for `a < b`, the continuous functions on `[a, b]` that have, at
some point of `[a, b)`, an upper right Dini derivative other than `+∞` and a lower right Dini
derivative other than `-∞` form a meagre set in the space `C(Icc a b, ℝ)` with the supremum
distance. So the typical continuous function on `[a, b]`, that is, every function outside a meagre
set, is differentiable at no point of `(a, b)`. Functions on `[a, b]` are extended to `ℝ` by
`Set.IccExtend`; at a point of `[a, b)` the right Dini derivatives depend on the values in `[a, b]`
only.

## Main results

- `isMeagre_setOf_exists_rightDini_finite`: the Banach–Mazurkiewicz theorem on `[a, b]`, `a < b`.
- `residual_forall_not_differentiableAt`: for `a < b`, the typical continuous function on `[a, b]`
  is differentiable at no point of `(a, b)`.

## Implementation notes

Hewitt and Stromberg approximate a continuous function by polygonal functions with steep teeth.
Here a cosine of small amplitude and small period is added to the function instead: since the
function is uniformly continuous, it changes by less than the cosine does over one period.

## References

- E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Springer-Verlag, 1965,
  §17, Theorem (17.8), p. 260.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Exercise (8.6), p. 42.
-/

public section

open Filter Set
open scoped Real Topology

namespace TauCeti.Real

/-- If at `x` the upper right Dini derivative of `f` is not `⊤` and the lower right one is not `⊥`,
then `|f y - f x| ≤ C * (y - x)` for some constant `C` and all `y > x` near `x`. -/
private theorem exists_eventually_abs_sub_le_of_rightDini_finite {f : ℝ → ℝ} {x : ℝ}
    (hu : upperRightDini f x ≠ ⊤) (hl : lowerRightDini f x ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] x, |f y - f x| ≤ C * (y - x) := by
  obtain ⟨c, hc, -⟩ := EReal.lt_iff_exists_real_btwn.1 hu.lt_top
  obtain ⟨d, -, hd⟩ := EReal.lt_iff_exists_real_btwn.1 hl.bot_lt
  rw [upperRightDini_def] at hc
  rw [lowerRightDini_def] at hd
  refine ⟨max |d| |c|, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hc, eventually_lt_of_lt_liminf hd,
    self_mem_nhdsWithin] with y hcy hdy hy
  have hxy : 0 < y - x := sub_pos.2 hy
  rw [← sub_smul_slope f x y, smul_eq_mul, abs_mul, abs_of_pos hxy, mul_comm]
  gcongr
  exact abs_le_max_abs_abs (EReal.coe_lt_coe_iff.1 hdy).le (EReal.coe_lt_coe_iff.1 hcy).le

/-- For `δ > 0` and `K` real, the continuous functions `g` on `[a, b]` that satisfy
`|g y - g x| ≤ K * (y - x)` on `(x, x + δ]`, for some `x ∈ [a, b - δ]`, form a nowhere dense set. -/
private theorem isNowhereDense_setOf_exists_forall_abs_sub_le {a b : ℝ} (hab : a ≤ b) (K : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    IsNowhereDense {g : C(Icc a b, ℝ) | ∃ x ∈ Icc a (b - δ), ∀ y ∈ Ioc x (x + δ),
      |IccExtend hab g y - IccExtend hab g x| ≤ K * (y - x)} := by
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro g₀ _ hg₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hg₀
  obtain ⟨d, hd, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g₀.continuous) (r / 8) (by positivity)
  -- The period `η` of the cosine that is added to `g₀`.
  obtain ⟨η, ⟨hηδ, hηd, hηK⟩, hη⟩ :
      ∃ η, (η < δ ∧ η < d ∧ |K| * η < r / 8) ∧ 0 < η := by
    have hK : Tendsto (fun η ↦ |K| * η) (𝓝 0) (𝓝 0) :=
      (continuous_const_mul |K|).tendsto' 0 0 (mul_zero _)
    have hsmall := (eventually_lt_nhds hδ).and
      ((eventually_lt_nhds hd).and (hK.eventually_lt_const (by positivity : 0 < r / 8)))
    exact ((hsmall.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  let c (t : ℝ) : ℝ := Real.cos (2 * π / η * t)
  let w : C(Icc a b, ℝ) := ⟨fun t ↦ r / 2 * c t, by fun_prop⟩
  have hw : g₀ + w ∈ Metric.ball g₀ r := by
    refine Metric.mem_ball.2 (((ContinuousMap.dist_le (by positivity)).2 fun t ↦ ?_).trans_lt
      (half_lt_self hr))
    have hc : |c t| ≤ 1 := Real.abs_cos_le_one _
    simpa [w, abs_mul, abs_of_pos hr] using mul_le_mul_of_nonneg_left hc (half_pos hr).le
  obtain ⟨g, ⟨x, hx, hxg⟩, hg⟩ := Metric.mem_closure_iff.1 (hball hw) (r / 16) (by positivity)
  -- Within one period to the right of `x` the cosine changes by at least `1`.
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Ioc x (x + η), 1 ≤ |c y - c x| := by
    have hc : Function.Periodic c η := by
      simpa [c, div_eq_mul_inv, mul_comm, Real.pi_ne_zero] using
        Real.cos_periodic.const_mul (2 * π / η)
    have hc₀ : c 0 = 1 := by simp [c]
    have hc₁ : c (η / 2) = -1 := by
      rw [← Real.cos_pi]
      exact congrArg Real.cos (by field_simp)
    rcases le_total (c x) 0 with h | h
    · obtain ⟨y, hy, hcy⟩ := hc.exists_mem_Ioc hη 0 x
      exact ⟨y, hy, le_abs.2 (.inl (by linarith))⟩
    · obtain ⟨y, hy, hcy⟩ := hc.exists_mem_Ioc hη (η / 2) x
      exact ⟨y, hy, le_abs.2 (.inr (by linarith))⟩
  have hxI : x ∈ Icc a b := ⟨hx.1, by linarith [hx.2]⟩
  have hyI : y ∈ Icc a b := ⟨hx.1.trans hy.1.le, by linarith [hx.2, hy.2]⟩
  have hslope := hxg y ⟨hy.1, by linarith [hy.2]⟩
  rw [IccExtend_of_mem _ _ hyI, IccExtend_of_mem _ _ hxI] at hslope
  have hg₀xy : |g₀ ⟨y, hyI⟩ - g₀ ⟨x, hxI⟩| < r / 8 := by
    refine hunif (Subtype.dist_eq _ _ |>.trans_lt ?_)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]
    linarith [hy.2]
  have hgy := (ContinuousMap.dist_apply_le_dist (f := g₀ + w) (g := g) ⟨y, hyI⟩).trans_lt hg
  have hgx := (ContinuousMap.dist_apply_le_dist (f := g₀ + w) (g := g) ⟨x, hxI⟩).trans_lt hg
  simp only [Real.dist_eq, ContinuousMap.add_apply, w, ContinuousMap.coe_mk] at hgy hgx
  have hKxy : K * (y - x) < r / 8 :=
    (mul_le_mul (le_abs_self K) (by linarith [hy.2]) (sub_nonneg.2 hy.1.le)
      (abs_nonneg K)).trans_lt hηK
  have hcxy : r / 2 ≤ |r / 2 * c y - r / 2 * c x| := by
    rw [← mul_sub, abs_mul, abs_of_pos (half_pos hr)]
    exact le_mul_of_one_le_right (half_pos hr).le hxy
  grind

/-- The **Banach–Mazurkiewicz theorem**: for `a < b`, the continuous functions on `[a, b]` having,
at some point of `[a, b)`, an upper right Dini derivative other than `+∞` and a lower right Dini
derivative other than `-∞` form a meagre set (Hewitt–Stromberg, (17.8)). -/
theorem isMeagre_setOf_exists_rightDini_finite {a b : ℝ} (hab : a < b) :
    IsMeagre {g : C(Icc a b, ℝ) | ∃ x ∈ Ico a b,
      upperRightDini (IccExtend hab.le ⇑g) x ≠ ⊤ ∧
        lowerRightDini (IccExtend hab.le ⇑g) x ≠ ⊥} := by
  refine (isMeagre_iUnion fun n : ℕ ↦ (isNowhereDense_setOf_exists_forall_abs_sub_le hab.le n
    (Nat.one_div_pos_of_nat (n := n) (α := ℝ))).isMeagre).mono ?_
  rintro g ⟨x, hx, hu, hl⟩
  obtain ⟨C, hC⟩ := exists_eventually_abs_sub_le_of_rightDini_finite hu hl
  obtain ⟨u, hxu, hCu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hC
  obtain ⟨n, hCn, hnu, hnb⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop C).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 hxu)).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 hx.2)))).exists
  refine mem_iUnion.2 ⟨n, x, ⟨hx.1, by linarith⟩, fun y hy ↦ ?_⟩
  exact (hCu ⟨hy.1, by linarith [hy.2]⟩).trans
    (mul_le_mul_of_nonneg_right hCn (sub_nonneg.2 hy.1.le))

/-- For `a < b`, the typical continuous function on `[a, b]` is differentiable at no point of
`(a, b)`: the continuous functions with this property form a residual set (Kechris, Exercise
(8.6)). -/
theorem residual_forall_not_differentiableAt {a b : ℝ} (hab : a < b) :
    ∀ᶠ g : C(Icc a b, ℝ) in residual C(Icc a b, ℝ),
      ∀ x ∈ Ioo a b, ¬ DifferentiableAt ℝ (IccExtend hab.le ⇑g) x := by
  have hmeagre := isMeagre_setOf_exists_rightDini_finite hab
  rw [IsMeagre] at hmeagre
  filter_upwards [hmeagre] with g hg x hx hd
  obtain ⟨hu, hl, -⟩ := hasDerivAt_iff_dini.1 hd.hasDerivAt
  exact hg ⟨x, Ioo_subset_Ico_self hx, hu.trans_ne (EReal.coe_ne_top _),
    hl.trans_ne (EReal.coe_ne_bot _)⟩

end TauCeti.Real
