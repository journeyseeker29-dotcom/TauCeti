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
import TauCeti.MeasureTheory.Integral.Exp.LipschitzWeight

/-!
# Weighted estimates for the resolvent of a complex divergence-form operator

Let `A` be a uniformly elliptic field of complex matrices on an open set `Ω ⊆ ℝ^ι`, with constants
`λ ≤ Λ`, and `J(u, v) = ∫_Ω ⟪A ∇u, ∇v⟫` the form of `-div A∇` on `W^{1,2}(Ω; ℂ)`
(`TauCeti.PDE.katoForm`). This file tests `⟪u, v⟫ + t² J(u, v)`, the form of `1 - t² div A∇`,
against `v = exp (2 (c / t) φ) u`, where `φ` is a bounded smooth `1`-Lipschitz function and
`c = √λ / (4 Λ)` is the Davies–Gaffney rate. This is Davies' method of exponential conjugation. It
gives a weighted energy estimate for the weak solutions of `u - t² div (A ∇u) = f + t div G`. For
`φ` close to the distance from the supports of `f` and `G`, that estimate becomes the off-diagonal
decay of the resolvent `(1 - t² div A∇)⁻¹` and of `(1 - t² div A∇)⁻¹ t div`, and of their gradients.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex.exists_value_eq_exp_mul_and_integral_le_re`: the function
  `v = exp (2 (c / t) φ) u` lies in `W^{1,2}(Ω; ℂ)`, and the real part of `⟪u, v⟫ + t² J(u, v)`
  controls the weighted `L²` norms of `u` and `t ∇u`.
* `TauCeti.PDE.IsUniformlyEllipticComplex.integral_exp_mul_norm_sq_add_le`: the weighted energy
  estimate for weak solutions.
* `TauCeti.PDE.IsUniformlyEllipticComplex.setIntegral_norm_sq_add_le_exp_neg_mul`: the off-diagonal
  (Davies–Gaffney) estimate.

## References

* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato square
  root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002), 633–654.
-/

public section

open Matrix MeasureTheory TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {lam Lam : ℝ}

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
private theorem re_inner_sub_le (hlam : 0 < lam) (hle : lam ≤ Lam) {t ψ : ℝ} (hψ : 0 ≤ ψ)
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

/-- Splitting a weighted integral of a linear combination. -/
private theorem integral_mul_add {X : Type*} [MeasurableSpace X] {ν : Measure X} {w p q : X → ℝ}
    (hp : Integrable (fun x ↦ w x * p x) ν) (hq : Integrable (fun x ↦ w x * q x) ν) (a b : ℝ) :
    ∫ x, w x * (a * p x + b * q x) ∂ν = a * ∫ x, w x * p x ∂ν + b * ∫ x, w x * q x ∂ν := by
  simp_rw [mul_add, mul_left_comm (w _)]
  rw [integral_add (hp.const_mul a) (hq.const_mul b), integral_const_mul, integral_const_mul]

/-- **Davies' test function for the form `J` of `-div A∇`.** Let `A` be uniformly elliptic on `Ω`,
with constants `λ ≤ Λ`, let `c = √λ / (4 Λ)` be the Davies–Gaffney rate, `t` a real number, and `φ`
a smooth `1`-Lipschitz function with `|φ| ≤ M`. For `u ∈ W^{1,2}(Ω; ℂ)` there is
`v ∈ W^{1,2}(Ω; ℂ)` with `v = ψ u` and `∇v = ψ ∇u + u ∇ψ` almost everywhere, where
`ψ = exp (2 (c / t) φ)`, and
`3/4 ∫ ψ ‖u‖² + 3λ/4 t² ∫ ψ ‖∇u‖² ≤ Re (⟪u, v⟫ + t² J(u, v))`. -/
theorem IsUniformlyEllipticComplex.exists_value_eq_exp_mul_and_integral_le_re
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) (t : ℝ) {φ : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} (hφ : ContDiff ℝ ∞ φ) (hφL : LipschitzWith 1 φ) (hφM : ∀ x, |φ x| ≤ M)
    (u : ComplexW12 μ Ω) :
    ∃ v : ComplexW12 μ Ω,
      (∀ᵐ x ∂μ.restrict Ω, ComplexW12.value v x =
        (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) * ComplexW12.value u x) ∧
      (∀ᵐ x ∂μ.restrict Ω, ComplexW12.gradient v x =
        (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) • ComplexW12.gradient u x +
          ComplexW12.value u x • EuclideanSpace.ofRealCLM
            (∇ (fun y ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x)) ∧
      (3 / 4) * ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
          ‖ComplexW12.value u x‖ ^ 2 ∂μ +
        (3 * lam / 4) * t ^ 2 * ∫ x in Ω, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) *
          ‖ComplexW12.gradient u x‖ ^ 2 ∂μ ≤
        (⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
          (t : ℂ) ^ 2 * katoForm hA.memLp_top_toEuclideanCLM u v).re := by
  have hb := exp_weight_bounds hφL hφM (2 * (daviesGaffneyRate lam Lam / t))
  have hψ := (contDiff_const (c := 2 * (daviesGaffneyRate lam Lam / t))).mul hφ |>.exp
  have hB := (abs_nonneg _).trans (hb 0).2.1
  have hv := ComplexW12.value_contDiffSMulL_ae hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  have hgv := ComplexW12.gradient_contDiffSMulL_ae hψ hB (fun x _ ↦ (hb x).2.1)
    (fun x _ ↦ (hb x).2.2) u
  set v := ComplexW12.contDiffSMulL _ hψ hB (fun x _ ↦ (hb x).2.1) (fun x _ ↦ (hb x).2.2) u
  refine ⟨v, hv, hgv, ?_⟩
  have hT := hA.memLp_top_toEuclideanCLM
  have hw : AEStronglyMeasurable
      (fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x)) (μ.restrict Ω) :=
    (Real.continuous_exp.comp (hφ.continuous.const_mul _)).aestronglyMeasurable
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
    (.of_forall fun x ↦ (hb x).1) ((Lp.memLp (ComplexW12.value u)).norm.integrable_sq.bdd_mul hw
      (.of_forall fun x ↦ (hb x).2.1))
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

/-- **Weighted energy estimate.** Let `A` be uniformly elliptic on `Ω`, with constants `λ ≤ Λ`, let
`c = √λ / (4 Λ)`, and let `u ∈ W^{1,2}(Ω; ℂ)` solve `u - t² div (A ∇u) = f + t div G` weakly, that
is, `⟪u, v⟫ + t² J(u, v) = ⟪f, v⟫ - t ⟪G, ∇v⟫` for all `v ∈ W^{1,2}(Ω; ℂ)`. If `φ` is a smooth
`1`-Lipschitz function with `|φ| ≤ M` and `ψ = exp (2 (c / t) φ)`, then
`∫ ψ (‖u‖² + λ t² ‖∇u‖²) ≤ ∫ ψ (4 ‖f‖² + 3/λ ‖G‖²)`. -/
theorem IsUniformlyEllipticComplex.integral_exp_mul_norm_sq_add_le
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) {t : ℝ}
    {u : ComplexW12 μ Ω}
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
  obtain ⟨v, hv, hgv, hlow⟩ := hA.exists_value_eq_exp_mul_and_integral_le_re t hφ hφL hφM u
  set k := 2 * (daviesGaffneyRate lam Lam / t)
  have hb := exp_weight_bounds hφL hφM k
  have hint {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (μ.restrict Ω)) :
      Integrable (fun x ↦ Real.exp (k * φ x) * ‖g x‖ ^ 2) (μ.restrict Ω) :=
    (Lp.memLp g).norm.integrable_sq.bdd_mul
      (Real.continuous_exp.comp (hφ.continuous.const_mul k)).aestronglyMeasurable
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
    simp only [Pi.sub_apply, Pi.add_apply, RCLike.re_eq_complex_re, hx]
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

/-- **Off-diagonal estimate for the resolvent of `-div A∇`.** Let `A` be uniformly elliptic on `Ω`,
with constants `λ ≤ Λ`, let `c = √λ / (4 Λ)` and `0 ≤ t`, and let `u ∈ W^{1,2}(Ω; ℂ)` solve
`u - t² div (A ∇u) = f + t div G` weakly, that is, `⟪u, v⟫ + t² J(u, v) = ⟪f, v⟫ - t ⟪G, ∇v⟫` for
all `v ∈ W^{1,2}(Ω; ℂ)`. If `f` and `G` vanish almost everywhere off `F`, and the points of `E` have
distance at least `d` from those of `F`, then
`∫_E (‖u‖² + λ t² ‖∇u‖²) ≤ exp (-(2 c d / t)) (4 ‖f‖² + 3/λ ‖G‖²)`. -/
theorem IsUniformlyEllipticComplex.setIntegral_norm_sq_add_le_exp_neg_mul
    (hA : IsUniformlyEllipticComplex (μ.restrict Ω) A lam Lam) {t : ℝ} (ht : 0 ≤ t)
    {u : ComplexW12 μ Ω}
    {f : Lp ℂ 2 (μ.restrict Ω)} {G : Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)}
    (hu : ∀ v : ComplexW12 μ Ω, ⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ +
      (t : ℂ) ^ 2 * katoForm hA.memLp_top_toEuclideanCLM u v =
        ⟪f, ComplexW12.value v⟫_ℂ - t * ⟪G, ComplexW12.gradient v⟫_ℂ)
    {E F : Set (EuclideanSpace ℝ ι)} {d : ℝ} (hEF : ∀ x ∈ E, ∀ y ∈ F, d ≤ dist x y)
    (hf : ∀ᵐ x ∂μ.restrict Ω, x ∉ F → f x = 0) (hG : ∀ᵐ x ∂μ.restrict Ω, x ∉ F → G x = 0) :
    ∫ x in E, (‖ComplexW12.value u x‖ ^ 2 + lam * t ^ 2 * ‖ComplexW12.gradient u x‖ ^ 2)
        ∂μ.restrict Ω ≤
      Real.exp (-(2 * daviesGaffneyRate lam Lam * d / t)) *
        (4 * ‖f‖ ^ 2 + 3 / lam * ‖G‖ ^ 2) := by
  have hlam := hA.pos
  have hsq {X : Type*} [NormedAddCommGroup X] (g : Lp X 2 (μ.restrict Ω)) :
      Integrable (fun x ↦ ‖g x‖ ^ 2) (μ.restrict Ω) := (Lp.memLp g).norm.integrable_sq
  refine (setIntegral_le_exp_neg_mul_integral_of_forall_integral_exp_mul_le
    (c := 2 * (daviesGaffneyRate lam Lam / t)) (b := fun x ↦ 4 * ‖f x‖ ^ 2 + 3 / lam * ‖G x‖ ^ 2)
    ((hsq _).add ((hsq _).const_mul _)) (.of_forall fun x ↦ by positivity)
    (.of_forall fun x ↦ by positivity) ?_
    (mul_nonneg zero_le_two (div_nonneg (daviesGaffneyRate_nonneg lam hA.upper_pos.le) ht)) hEF
    fun φ M hφ hφL hφM ↦ hA.integral_exp_mul_norm_sq_add_le hu hφ hφL hφM).trans_eq ?_
  · filter_upwards [hf, hG] with x hfx hGx hx
    simp [hfx hx, hGx hx]
  · rw [integral_add ((hsq f).const_mul 4) ((hsq G).const_mul _), integral_const_mul,
      integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
    congr 2
    ring

end TauCeti.PDE
