/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Complex
public import TauCeti.Analysis.PDE.Kato.Form
public import TauCeti.Analysis.PDE.Kato.OffDiagonal
import TauCeti.Analysis.Sobolev.W1p.Complex.Multiplication

/-!
# Weighted energy estimate for the resolvent of a complex divergence-form operator
-/

public section

open Matrix MeasureTheory TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {lam Lam t : ℝ}

/-- An exponential weight `exp (k φ)`, for a `1`-Lipschitz function `φ` with `|φ| ≤ M`, is bounded
together with its gradient. -/
private theorem exp_weight_bounds {φ : EuclideanSpace ℝ ι → ℝ} (hφL : LipschitzWith 1 φ) {M : ℝ}
    (hφM : ∀ x, |φ x| ≤ M) (k : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖∇ φ x‖ ≤ 1 ∧ |Real.exp (k * φ x)| ≤ (1 + |k|) * Real.exp (|k| * M) ∧
      ‖∇ (fun y ↦ Real.exp (k * φ y)) x‖ ≤ (1 + |k|) * Real.exp (|k| * M) := by
  have hgrad : ‖∇ φ x‖ ≤ 1 := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφL
  have hexp : Real.exp (k * φ x) ≤ Real.exp (|k| * M) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφM x) (abs_nonneg k)
  refine ⟨hgrad, ?_, ?_⟩
  · rw [Real.abs_exp]
    nlinarith [abs_nonneg k, Real.exp_nonneg (|k| * M)]
  · rw [norm_gradient_exp_const_mul]
    calc |k| * Real.exp (k * φ x) * ‖∇ φ x‖ ≤ |k| * Real.exp (|k| * M) * 1 := by gcongr
      _ ≤ (1 + |k|) * Real.exp (|k| * M) := by nlinarith [Real.exp_nonneg (|k| * M)]

/-- Pointwise bound of the forcing terms `f` and `t div G`, tested against `ψ u`. -/
private theorem re_inner_sub_le (hlam : 0 < lam) (hle : lam ≤ Lam) {ψ : ℝ} (hψ : 0 ≤ ψ)
    {f u : ℂ} {G g z : EuclideanSpace ℂ ι}
    (hz : ‖z‖ ≤ ψ * (‖g‖ + |2 * (daviesGaffneyRate lam Lam / t)| * ‖u‖)) :
    (⟪f, (ψ : ℂ) * u⟫_ℂ).re - t * (⟪G, z⟫_ℂ).re ≤
      ψ * (1 / 4 * ‖u‖ ^ 2 + lam / 4 * t ^ 2 * ‖g‖ ^ 2) +
        ψ * (2 * ‖f‖ ^ 2 + 3 / (2 * lam) * ‖G‖ ^ 2) := by
  have hLam := hlam.trans_le hle
  set c := daviesGaffneyRate lam Lam
  have hc : 0 ≤ c := daviesGaffneyRate_nonneg lam hLam.le
  have hc2 : 8 * c ^ 2 ≤ 1 / (2 * lam) := by
    have h1 : c ^ 2 * Lam ^ 2 = lam / 16 := by
      rw [← mul_pow, daviesGaffneyRate_mul hLam.ne', div_pow, Real.sq_sqrt hlam.le]
      norm_num
    have h2 : c ^ 2 * lam ^ 2 ≤ lam / 16 := h1 ▸ by gcongr
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hlam
    linarith
  have htc : |t| * |2 * (c / t)| ≤ 2 * c := by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using hc
    · rw [← abs_mul, mul_left_comm, mul_div_cancel₀ _ ht, abs_of_nonneg (by positivity)]
  have hf : (⟪f, (ψ : ℂ) * u⟫_ℂ).re ≤ ψ * (‖f‖ * ‖u‖) := by
    rw [← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) hψ
  have hG : -(t * (⟪G, z⟫_ℂ).re) ≤ ψ * (‖G‖ * (|t| * ‖g‖ + 2 * c * ‖u‖)) := by
    calc -(t * (⟪G, z⟫_ℂ).re) ≤ |t| * |(⟪G, z⟫_ℂ).re| := (neg_le_abs _).trans_eq (abs_mul _ _)
      _ ≤ |t| * (‖G‖ * (ψ * (‖g‖ + |2 * (c / t)| * ‖u‖))) := by
          gcongr
          exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
      _ = ψ * (‖G‖ * (|t| * ‖g‖ + |t| * |2 * (c / t)| * ‖u‖)) := by ring
      _ ≤ _ := by gcongr
  have hreal : ‖f‖ * ‖u‖ + ‖G‖ * (|t| * ‖g‖ + 2 * c * ‖u‖) ≤
      1 / 4 * ‖u‖ ^ 2 + lam / 4 * t ^ 2 * ‖g‖ ^ 2 +
        (2 * ‖f‖ ^ 2 + 3 / (2 * lam) * ‖G‖ ^ 2) := by
    have h1 : ‖G‖ * (|t| * ‖g‖) ≤ lam / 4 * t ^ 2 * ‖g‖ ^ 2 + 1 / lam * ‖G‖ ^ 2 := by
      have h := div_nonneg (sq_nonneg (lam * (|t| * ‖g‖) - 2 * ‖G‖)) (by positivity : 0 ≤ 4 * lam)
      rw [show (lam * (|t| * ‖g‖) - 2 * ‖G‖) ^ 2 / (4 * lam) = lam / 4 * |t| ^ 2 * ‖g‖ ^ 2 +
        1 / lam * ‖G‖ ^ 2 - ‖G‖ * (|t| * ‖g‖) by field_simp; ring, sq_abs] at h
      linarith
    have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖G‖)
    have h3 : 3 / (2 * lam) * ‖G‖ ^ 2 = 1 / lam * ‖G‖ ^ 2 + 1 / (2 * lam) * ‖G‖ ^ 2 := by
      field_simp; ring
    linarith [sq_nonneg (‖u‖ - 4 * ‖f‖), sq_nonneg (‖u‖ - 8 * c * ‖G‖)]
  linarith [mul_le_mul_of_nonneg_left hreal hψ]

variable [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ}

/-- The real part of the inner product of `L²(ν; F)` is the integral of the real part of the
pointwise inner product. -/
private theorem re_inner_eq_integral {X F : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f g : Lp F 2 ν) :
    (⟪f, g⟫_ℂ).re = ∫ x, (⟪f x, g x⟫_ℂ).re ∂ν := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner f g)).symm

private theorem integral_mul_add {X : Type*} [MeasurableSpace X] {ν : Measure X} {w p q : X → ℝ}
    (hp : Integrable (fun x ↦ w x * p x) ν) (hq : Integrable (fun x ↦ w x * q x) ν) (a b : ℝ) :
    ∫ x, w x * (a * p x + b * q x) ∂ν = a * ∫ x, w x * p x ∂ν + b * ∫ x, w x * q x ∂ν := by
  simp_rw [mul_add, mul_left_comm (w _)]
  rw [integral_add (hp.const_mul a) (hq.const_mul b), integral_const_mul, integral_const_mul]

/-- The weighted lower bound for the form `⟪u, v⟫ + t² J(u, v)` at the test function
`v = exp (2 (c / t) φ) u`, with `c` the Davies–Gaffney rate. -/
private theorem integral_weight_le_re (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam)
    {u v : ComplexW12 μ Ω} {φ : EuclideanSpace ℝ ι → ℝ} {B : ℝ} (hφ : Continuous φ)
    (hφ1 : ∀ x, ‖∇ φ x‖ ≤ 1)
    (hB : ∀ x, |Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)| ≤ B)
    (hv : ∀ᵐ x ∂μ.restrict Ω, ComplexW12.value v x =
      (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) * ComplexW12.value u x)
    (hgv : ∀ᵐ x ∂μ.restrict Ω, ComplexW12.gradient v x =
      (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) • ComplexW12.gradient u x +
        ComplexW12.value u x • EuclideanSpace.ofRealCLM
          (∇ (fun y ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x)) :
    (3 / 4) * ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
        ‖ComplexW12.value u x‖ ^ 2 ∂μ +
      (3 * lam / 4) * t ^ 2 * ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
        ‖ComplexW12.gradient u x‖ ^ 2 ∂μ ≤
      (⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
        (t : ℂ) ^ 2 * katoForm hA.memLp_top_toEuclideanCLM u v).re := by
  have hT := hA.memLp_top_toEuclideanCLM
  have hw : AEStronglyMeasurable
      (fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)) (μ.restrict Ω) :=
    (Real.continuous_exp.comp (hφ.const_mul _)).aestronglyMeasurable
  have hint : Integrable (fun x ↦ ⟪toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x),
      ComplexW12.gradient v x⟫_ℂ) (μ.restrict Ω) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (Lp.operatorMultiplication 2 (hT.toLp _)
      (ComplexW12.gradient u)) (ComplexW12.gradient v)).congr ?_
    filter_upwards [Lp.operatorMultiplication_ae (hT.toLp _) (ComplexW12.gradient u),
      hT.coeFn_toLp] with x hx hTx
    rw [hx, hTx]
  refine (daviesGaffney_weighted_energy_le hA.pos.le
    (w := fun x ↦ toEuclideanCLM (𝕜 := ℂ) (A x) (ComplexW12.gradient u x))
    (hA.accretive.mono fun x hx ↦ hx _)
    (hA.ae_norm_toEuclideanCLM_le.mono fun x hx ↦ ContinuousLinearMap.le_of_opNorm_le _ hx _)
    (.of_forall hφ1) ((Lp.memLp (ComplexW12.value u)).norm.integrable_sq.bdd_mul hw (.of_forall hB))
    (hint.re.congr (hgv.mono fun x hx ↦ by simp only [hx, RCLike.re_eq_complex_re]))
    (hw.mul ((Lp.aestronglyMeasurable (ComplexW12.gradient u)).norm.pow 2))).trans_eq ?_
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, re_inner_eq_integral,
    katoForm_apply]
  congr 1
  · refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
    simp only [hx]
    rw [← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq]
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    congr 1
    exact integral_congr_ae (hgv.mono fun x hx ↦ by simp only [hx, RCLike.re_eq_complex_re])

theorem IsUniformlyEllipticComplex.integral_exp_mul_norm_sq_add_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) {u : ComplexW12 μ Ω}
    {f : Lp ℂ 2 (μ.restrict Ω)} {G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)}
    (hu : ∀ v : ComplexW12 μ Ω, ⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
      (t : ℂ) ^ 2 * katoForm hA.memLp_top_toEuclideanCLM u v =
        ⟪f, ComplexW12.value v⟫_ℂ - t * ⟪G, ComplexW12.gradient v⟫_ℂ)
    {φ : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hφ : ContDiff ℝ ∞ φ) (hφL : LipschitzWith 1 φ)
    (hφM : ∀ x, |φ x| ≤ M) :
    ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
        (‖ComplexW12.value u x‖ ^ 2 + lam * t ^ 2 * ‖ComplexW12.gradient u x‖ ^ 2) ∂μ ≤
      ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
        (4 * ‖f x‖ ^ 2 + 3 / lam * ‖G x‖ ^ 2) ∂μ := by
  set k := 2 * (daviesGaffneyRate lam Lam / t) with hk
  have hb := exp_weight_bounds hφL hφM k
  have hψ : ContDiff ℝ ∞ fun x ↦ Real.exp (k * φ x) := (contDiff_const.mul hφ).exp
  have hB : 0 ≤ (1 + |k|) * Real.exp (|k| * M) := by positivity
  set v := ComplexW12.contDiffSMulL (μ := μ) (Ω := Ω) _ hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  have hv := ComplexW12.value_contDiffSMulL_ae hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  have hgv := ComplexW12.gradient_contDiffSMulL_ae hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  have hlow := integral_weight_le_re hA hφ.continuous (fun x ↦ (hb x).1) (fun x ↦ (hb x).2.1)
    hv hgv
  have hint {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (μ.restrict Ω)) :
      Integrable (fun x ↦ Real.exp (k * φ x) * ‖g x‖ ^ 2) (μ.restrict Ω) :=
    (Lp.memLp g).norm.integrable_sq.bdd_mul hψ.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ (hb x).2.1)
  have hint2 {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
      (g : Lp F 2 (μ.restrict Ω)) (g' : Lp F' 2 (μ.restrict Ω)) (a b : ℝ) :
      Integrable (fun x ↦ Real.exp (k * φ x) * (a * ‖g x‖ ^ 2 + b * ‖g' x‖ ^ 2))
        (μ.restrict Ω) := by
    simp_rw [mul_add, mul_left_comm (Real.exp _)]
    exact ((hint g).const_mul a).add ((hint g').const_mul b)
  have hfv := (L2.integrable_inner (𝕜 := ℂ) f (ComplexW12.value v)).re
  have hGv := (L2.integrable_inner (𝕜 := ℂ) G (ComplexW12.gradient v)).re.const_mul t
  have hup := integral_mono_ae (hfv.sub hGv) ((hint2 (ComplexW12.value u) (ComplexW12.gradient u)
      (1 / 4) (lam / 4 * t ^ 2)).add (hint2 f G 2 (3 / (2 * lam)))) (by
    filter_upwards [hv, hgv] with x hx hgx
    simp only [Pi.sub_apply, Pi.add_apply, RCLike.re_eq_complex_re, v, hx]
    refine re_inner_sub_le hA.pos hA.le (Real.exp_nonneg _) ?_
    rw [hgx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, EuclideanSpace.norm_ofRealCLM, norm_gradient_exp_const_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_add]
    gcongr
    calc _ ≤ ‖ComplexW12.value u x‖ * (|k| * Real.exp (k * φ x) * 1) := by gcongr; exact (hb x).1
      _ = _ := by ring)
  simp only [Pi.sub_apply, Pi.add_apply, RCLike.re_eq_complex_re] at hup
  rw [integral_sub hfv hGv, integral_add (hint2 _ _ _ _) (hint2 _ _ _ _), integral_const_mul,
    integral_mul_add (hint _) (hint _), integral_mul_add (hint _) (hint _)] at hup
  rw [hu v, Complex.sub_re, Complex.re_ofReal_mul, re_inner_eq_integral,
    re_inner_eq_integral] at hlow
  have hl := integral_mul_add (hint (ComplexW12.value u)) (hint (ComplexW12.gradient u)) 1
    (lam * t ^ 2)
  simp only [one_mul] at hl
  rw [hl, integral_mul_add (hint _) (hint _)]
  have : 3 / lam = 2 * (3 / (2 * lam)) := by field_simp
  rw [this]
  linarith

end TauCeti.PDE
