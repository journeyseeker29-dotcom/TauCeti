/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complexification of `ℝⁿ`-valued Lebesgue spaces and of operators between them

A bounded real-linear operator `S : Lᵃ(μ; ℝⁿ) → Lᵇ(ν; ℝᵐ)` extends to the complex-linear operator
`S_ℂ (f + i g) = S f + i S g` from `Lᵃ(μ; ℂⁿ)` to `Lᵇ(ν; ℂᵐ)`
(`ContinuousLinearMap.complexifyLp`), with real and imaginary parts taken componentwise by
`EuclideanSpace.reCLM` and `EuclideanSpace.imCLM`. This lets results about complex operators, such
as the Riesz–Thorin theorem, be applied to real ones.

* On real functions the extension is `S` itself
  (`ContinuousLinearMap.complexifyLp_ofRealCLM_compLp`), its real and imaginary parts are `S`
  applied to those of its argument (`ContinuousLinearMap.reCLM_compLp_complexifyLp`,
  `ContinuousLinearMap.imCLM_compLp_complexifyLp`), and extensions of operators that agree on
  common elements agree on common elements (`ContinuousLinearMap.complexifyLp_ae_eq`). These are
  stated in simp normal form, with `compLp` rather than `compLpL`; together with
  `EuclideanSpace.reCLM_comp_ofRealCLM` and `EuclideanSpace.imCLM_comp_ofRealCLM`, `simp` reads off
  the real and imaginary parts of a real function read as a complex one.
* The extension has norm at most `2 ‖S‖` (`ContinuousLinearMap.norm_complexifyLp_apply_le`). On
  `L²` it has norm at most `‖S‖` (`ContinuousLinearMap.norm_complexifyLp_apply_le_of_two`), since
  `‖f + i g‖₂² = ‖f‖₂² + ‖g‖₂²` for real `f, g`
  (`ContinuousLinearMap.norm_ofRealCLM_compLpL_add_I_smul_sq`).

The space `Lᵖ(μ; ℂⁿ)` is itself the complexification of `Lᵖ(μ; ℝⁿ)`:
`MeasureTheory.Lp.euclideanComplexificationEquiv`, the `ℂⁿ`-valued counterpart of
`MeasureTheory.Lp.complexificationEquiv`, is the continuous complex-linear equivalence from
`WithLp 2 (Complexification (Lᵖ(μ; ℝⁿ)))` to `Lᵖ(μ; ℂⁿ)` sending `f + i g` to `f + i g`. For
`p = 2` it is isometric (`MeasureTheory.Lp.norm_euclideanComplexificationEquiv_two`).

Reading a real function as a complex one preserves every `Lᵖ` norm
(`TauCeti.eLpNorm_ofRealCLM_comp`).
-/

public section

noncomputable section

open MeasureTheory EuclideanSpace
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace TauCeti

/-- Reading a real `ℝⁿ`-valued function as a complex one preserves its `Lᵖ` norm. -/
theorem eLpNorm_ofRealCLM_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable g μ) (p : ℝ≥0∞) :
    eLpNorm (fun x => ofRealCLM (g x)) p μ = eLpNorm g p μ :=
  eLpNorm_congr_norm_ae (ofRealCLM.continuous.comp_aestronglyMeasurable hg) hg
    (.of_forall fun x => norm_ofRealCLM (g x))

end TauCeti

namespace ContinuousLinearMap

section Complexify

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]

/-- The real part of `c • F` is `Re c • Re F - Im c • Im F`. -/
theorem reCLM_compLpL_smul (c : ℂ) (F : Lp (EuclideanSpace ℂ ι) a μ) :
    reCLM.compLpL a μ (c • F) =
      c.re • reCLM.compLpL a μ F - c.im • imCLM.compLpL a μ F := by
  refine Lp.ext ?_
  filter_upwards [reCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_sub (c.re • reCLM.compLpL a μ F) (c.im • imCLM.compLpL a μ F),
    Lp.coeFn_smul c.re (reCLM.compLpL a μ F), Lp.coeFn_smul c.im (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.sub_apply, Pi.smul_apply, reCLM_smul]

/-- The imaginary part of `c • F` is `Im c • Re F + Re c • Im F`. -/
theorem imCLM_compLpL_smul (c : ℂ) (F : Lp (EuclideanSpace ℂ ι) a μ) :
    imCLM.compLpL a μ (c • F) =
      c.im • reCLM.compLpL a μ F + c.re • imCLM.compLpL a μ F := by
  refine Lp.ext ?_
  filter_upwards [imCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_add (c.im • reCLM.compLpL a μ F) (c.re • imCLM.compLpL a μ F),
    Lp.coeFn_smul c.im (reCLM.compLpL a μ F), Lp.coeFn_smul c.re (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.add_apply, Pi.smul_apply, imCLM_smul]

/-- For real `f, g ∈ Lᵃ`, `f + i g` is the function `x ↦ f x + i g x` almost everywhere. -/
theorem coeFn_ofRealCLM_compLpL_add_I_smul (f g : Lp (EuclideanSpace ℝ ι) a μ) :
    ⇑(ofRealCLM.compLpL a μ f + Complex.I • ofRealCLM.compLpL a μ g) =ᵐ[μ]
      fun x ↦ ofRealCLM (f x) + Complex.I • ofRealCLM (g x) := by
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL a μ f) (Complex.I • ofRealCLM.compLpL a μ g),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL a μ g), ofRealCLM.coeFn_compLpL f,
    ofRealCLM.coeFn_compLpL g] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄]

/-- A complex function in `Lᵃ` is its real part plus `i` times its imaginary part. -/
theorem ofRealCLM_compLpL_reCLM_add_I_smul (F : Lp (EuclideanSpace ℂ ι) a μ) :
    ofRealCLM.compLpL a μ (reCLM.compLpL a μ F) +
      Complex.I • ofRealCLM.compLpL a μ (imCLM.compLpL a μ F) = F := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL a μ (reCLM.compLpL a μ F))
      (Complex.I • ofRealCLM.compLpL a μ (imCLM.compLpL a μ F)),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL a μ (imCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (reCLM.compLpL a μ F), ofRealCLM.coeFn_compLpL (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆, ofRealCLM_reCLM_add_I_smul]

/-- The complex-linear extension `S_ℂ (f + i g) = S f + i S g` of a real operator between
Lebesgue spaces of `ℝⁿ`- and `ℝᵐ`-valued functions. -/
def complexifyLp (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν) :
    Lp (EuclideanSpace ℂ ι) a μ →L[ℂ] Lp (EuclideanSpace ℂ κ) b ν where
  toFun F := ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)) +
    Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))
  map_add' F G := by
    simp only [map_add, smul_add]
    abel
  map_smul' c F := by
    rw [reCLM_compLpL_smul, imCLM_compLpL_smul]
    simp only [map_sub, map_add, map_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> simp only [Complex.coe_algebraMap]
    · ring
    · linear_combination (-(c.im : ℂ)) * Complex.I_sq
  cont := by fun_prop

/-- The complexification sends `F` to `S (Re F) + i S (Im F)`. -/
theorem complexifyLp_apply
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    S.complexifyLp F = ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)) +
      Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F)) :=
  (rfl)

/-- The complexification has norm at most `2 ‖S‖`. -/
theorem norm_complexifyLp_apply_le
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) : ‖S.complexifyLp F‖ ≤ 2 * ‖S‖ * ‖F‖ := by
  have hS (L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι) (hL : ‖L‖ ≤ 1) :
      ‖ofRealCLM.compLpL b ν (S (L.compLpL a μ F))‖ ≤ ‖S‖ * ‖F‖ := by
    have h₁ : ‖ofRealCLM.compLpL b ν (S (L.compLpL a μ F))‖ ≤ ‖S (L.compLpL a μ F)‖ :=
      ((ofRealCLM (ι := κ)).norm_compLp_le _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_ofRealCLM_le (ι := κ)))
    have h₂ := S.le_opNorm (L.compLpL a μ F)
    have h₃ : ‖L.compLpL a μ F‖ ≤ ‖F‖ :=
      (L.norm_compLp_le F).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)))
  rw [complexifyLp_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, two_mul, add_mul]
  exact add_le_add (hS _ opNorm_reCLM_le) (hS _ opNorm_imCLM_le)

/-- On real functions the complexification is the operator itself. -/
@[simp]
theorem complexifyLp_ofRealCLM_compLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (f : Lp (EuclideanSpace ℝ ι) a μ) :
    S.complexifyLp (ofRealCLM.compLp f) = ofRealCLM.compLp (S f) := by
  simp [complexifyLp_apply]

/-- The real part of the complexification is the operator applied to the real part. -/
@[simp]
theorem reCLM_compLp_complexifyLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    reCLM.compLp (S.complexifyLp F) = S (reCLM.compLp F) := by
  rw [← compLpL_apply (p := b) (μ := ν), complexifyLp_apply, map_add, reCLM_compLpL_smul]
  simp

/-- The imaginary part of the complexification is the operator applied to the imaginary part. -/
@[simp]
theorem imCLM_compLp_complexifyLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    imCLM.compLp (S.complexifyLp F) = S (imCLM.compLp F) := by
  rw [← compLpL_apply (p := b) (μ := ν), complexifyLp_apply, map_add, imCLM_compLpL_smul]
  simp

/-- Two real operators that agree on common elements have complexifications that agree on common
elements. -/
theorem complexifyLp_ae_eq {a' b' : ℝ≥0∞} [Fact (1 ≤ a')] [Fact (1 ≤ b')]
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (S' : Lp (EuclideanSpace ℝ ι) a' μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b' ν)
    (h : ∀ (f : Lp (EuclideanSpace ℝ ι) a μ) (f' : Lp (EuclideanSpace ℝ ι) a' μ),
      ⇑f =ᵐ[μ] ⇑f' → ⇑(S f) =ᵐ[ν] ⇑(S' f'))
    (F : Lp (EuclideanSpace ℂ ι) a μ) (F' : Lp (EuclideanSpace ℂ ι) a' μ) (hF : ⇑F =ᵐ[μ] ⇑F') :
    ⇑(S.complexifyLp F) =ᵐ[ν] ⇑(S'.complexifyLp F') := by
  have hpart (L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι) :
      ⇑(L.compLpL a μ F) =ᵐ[μ] ⇑(L.compLpL a' μ F') := by
    filter_upwards [L.coeFn_compLpL F, L.coeFn_compLpL F', hF] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [complexifyLp_apply, complexifyLp_apply]
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)))
      (Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))),
    Lp.coeFn_add (ofRealCLM.compLpL b' ν (S' (reCLM.compLpL a' μ F')))
      (Complex.I • ofRealCLM.compLpL b' ν (S' (imCLM.compLpL a' μ F'))),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL b' ν (S' (imCLM.compLpL a' μ F'))),
    ofRealCLM.coeFn_compLpL (S (reCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (S' (reCLM.compLpL a' μ F')),
    ofRealCLM.coeFn_compLpL (S (imCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (S' (imCLM.compLpL a' μ F')),
    h _ _ (hpart reCLM), h _ _ (hpart imCLM)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  simp only [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅, h₆, h₇, h₈, h₉, h₁₀]

end Complexify

/-! ### The complexification on `L²` -/

section Two

variable {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}

/-- For real `A, B ∈ L²`, `‖A + i B‖₂² = ‖A‖₂² + ‖B‖₂²`. -/
theorem norm_ofRealCLM_compLpL_add_I_smul_sq (A B : Lp (EuclideanSpace ℝ κ) 2 ν) :
    ‖ofRealCLM.compLpL 2 ν A + Complex.I • ofRealCLM.compLpL 2 ν B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_add
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).1 (Lp.memLp A))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable B)).1 (Lp.memLp B))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealCLM_compLpL_add_I_smul A B] with x hx
  rw [hx, norm_ofRealCLM_add_I_smul_sq]

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- On `L²` the complexification has the norm bound of the operator itself. -/
theorem norm_complexifyLp_apply_le_of_two
    (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : ‖S.complexifyLp F‖ ≤ ‖S‖ * ‖F‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [complexifyLp_apply, norm_ofRealCLM_compLpL_add_I_smul_sq, mul_pow,
    ← ofRealCLM_compLpL_reCLM_add_I_smul F, norm_ofRealCLM_compLpL_add_I_smul_sq,
    ofRealCLM_compLpL_reCLM_add_I_smul F, mul_add]
  have hle (G : Lp (EuclideanSpace ℝ ι) 2 μ) : ‖S G‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖G‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm G) 2
  exact add_le_add (hle _) (hle _)

end Two

end ContinuousLinearMap

/-! ### `Lᵖ(μ; ℂⁿ)` as a complexification -/

namespace MeasureTheory.Lp

open TauCeti WithLp

variable {α : Type*} {_ : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α}

section Equiv

variable [Fact (1 ≤ p)]

variable (p μ) in
/-- **`Lᵖ(μ; ℂⁿ)` is the complexification of `Lᵖ(μ; ℝⁿ)`**: the continuous complex-linear
equivalence from the `L²` complexification of `Lᵖ(μ; ℝⁿ)` to `Lᵖ(μ; ℂⁿ)` sending `f + i g` to the
function `f + i g`. Its inverse takes the componentwise real and imaginary parts. -/
def euclideanComplexificationEquiv :
    WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) p μ)) ≃L[ℂ] Lp (EuclideanSpace ℂ ι) p μ :=
  ({ toFun F := toLp 2 ⟨EuclideanSpace.reCLM.compLpL p μ F, EuclideanSpace.imCLM.compLpL p μ F⟩
     map_add' F G := by refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;> simp
     map_smul' c F := by
       refine ofLp_injective 2 (Complexification.ext ?_ ?_)
       · simp only [ofLp_smul, Complexification.smul_re, RingHom.id_apply]
         exact ContinuousLinearMap.reCLM_compLpL_smul c F
       · simp only [ofLp_smul, Complexification.smul_im, RingHom.id_apply]
         exact ContinuousLinearMap.imCLM_compLpL_smul c F
     invFun z := EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.re +
       Complex.I • EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.im
     left_inv F := ContinuousLinearMap.ofRealCLM_compLpL_reCLM_add_I_smul F
     right_inv z := by
       have hre : EuclideanSpace.reCLM.compLpL p μ (EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.re +
           Complex.I • EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.im) = z.ofLp.re := by
         rw [map_add, ContinuousLinearMap.reCLM_compLpL_smul]
         simp
       have him : EuclideanSpace.imCLM.compLpL p μ (EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.re +
           Complex.I • EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.im) = z.ofLp.im := by
         rw [map_add, ContinuousLinearMap.imCLM_compLpL_smul]
         simp
       exact ofLp_injective 2 (Complexification.ext hre him)
     continuous_toFun :=
       ((complexificationEquivProd (Lp (EuclideanSpace ℝ ι) p μ)).symm.continuous.comp
         ((prod_continuous_toLp 2 _ _).comp
           (((EuclideanSpace.reCLM (ι := ι)).compLpL p μ).continuous.prodMk
             ((EuclideanSpace.imCLM (ι := ι)).compLpL p μ).continuous))).congr
         fun _ ↦ complexificationEquivProd_symm_apply _
     continuous_invFun := by
       have h := (prod_continuous_ofLp 2 (Lp (EuclideanSpace ℝ ι) p μ)
         (Lp (EuclideanSpace ℝ ι) p μ)).comp
           (complexificationEquivProd (Lp (EuclideanSpace ℝ ι) p μ)).continuous
       simp only [Function.comp_def, complexificationEquivProd_apply] at h
       have hL := ((EuclideanSpace.ofRealCLM (ι := ι)).compLpL p μ).continuous
       exact (hL.comp h.fst).add ((hL.comp h.snd).const_smul Complex.I) } :
    Lp (EuclideanSpace ℂ ι) p μ ≃L[ℂ]
      WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) p μ))).symm

/-- `MeasureTheory.Lp.euclideanComplexificationEquiv` sends `f + i g` to `f + i g`. -/
theorem euclideanComplexificationEquiv_apply
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) p μ))) :
    euclideanComplexificationEquiv p μ z = EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.re +
      Complex.I • EuclideanSpace.ofRealCLM.compLpL p μ z.ofLp.im :=
  (rfl)

/-- The inverse of `MeasureTheory.Lp.euclideanComplexificationEquiv` takes the componentwise real
and imaginary parts. -/
@[simp]
theorem euclideanComplexificationEquiv_symm_apply (F : Lp (EuclideanSpace ℂ ι) p μ) :
    (euclideanComplexificationEquiv p μ).symm F =
      toLp 2 ⟨EuclideanSpace.reCLM.compLp F, EuclideanSpace.imCLM.compLp F⟩ := by
  rw [ContinuousLinearEquiv.symm_apply_eq, euclideanComplexificationEquiv_apply]
  simpa only [ContinuousLinearMap.compLpL_apply] using
    (ContinuousLinearMap.ofRealCLM_compLpL_reCLM_add_I_smul F).symm

/-- The image of `f + i g` under `MeasureTheory.Lp.euclideanComplexificationEquiv` is the function
`x ↦ f x + i g x` almost everywhere. -/
theorem coeFn_euclideanComplexificationEquiv
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) p μ))) :
    euclideanComplexificationEquiv p μ z =ᵐ[μ] fun x ↦
      EuclideanSpace.ofRealCLM (z.ofLp.re x) +
        Complex.I • EuclideanSpace.ofRealCLM (z.ofLp.im x) := by
  simpa only [euclideanComplexificationEquiv_apply, ContinuousLinearMap.compLpL_apply] using
    ContinuousLinearMap.coeFn_ofRealCLM_compLpL_add_I_smul z.ofLp.re z.ofLp.im

/-- The componentwise real part of the image of `f + i g` under
`MeasureTheory.Lp.euclideanComplexificationEquiv` is `f`. -/
@[simp]
theorem reCLM_compLp_euclideanComplexificationEquiv
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) p μ))) :
    EuclideanSpace.reCLM.compLp (euclideanComplexificationEquiv p μ z) = z.ofLp.re := by
  have h := congrArg (fun w ↦ w.ofLp.re) ((euclideanComplexificationEquiv p μ).symm_apply_apply z)
  simpa only [euclideanComplexificationEquiv_symm_apply, ofLp_toLp] using h

/-- The componentwise imaginary part of the image of `f + i g` under
`MeasureTheory.Lp.euclideanComplexificationEquiv` is `g`. -/
@[simp]
theorem imCLM_compLp_euclideanComplexificationEquiv
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) p μ))) :
    EuclideanSpace.imCLM.compLp (euclideanComplexificationEquiv p μ z) = z.ofLp.im := by
  have h := congrArg (fun w ↦ w.ofLp.im) ((euclideanComplexificationEquiv p μ).symm_apply_apply z)
  simpa only [euclideanComplexificationEquiv_symm_apply, ofLp_toLp] using h

end Equiv

/-- For `p = 2`, `MeasureTheory.Lp.euclideanComplexificationEquiv` is isometric: the norm of
`f + i g` in `L²(μ; ℂⁿ)` is `√(‖f‖₂² + ‖g‖₂²)`. -/
@[simp]
theorem norm_euclideanComplexificationEquiv_two
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    ‖euclideanComplexificationEquiv 2 μ z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq z,
    euclideanComplexificationEquiv_apply]
  simpa only [ContinuousLinearMap.compLpL_apply] using
    ContinuousLinearMap.norm_ofRealCLM_compLpL_add_I_smul_sq z.ofLp.re z.ofLp.im

/-- For `p = 2`, the inverse of `MeasureTheory.Lp.euclideanComplexificationEquiv` is isometric. -/
theorem norm_euclideanComplexificationEquiv_symm_two (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ‖(euclideanComplexificationEquiv 2 μ).symm F‖ = ‖F‖ := by
  rw [← norm_euclideanComplexificationEquiv_two, ContinuousLinearEquiv.apply_symm_apply]

end MeasureTheory.Lp
