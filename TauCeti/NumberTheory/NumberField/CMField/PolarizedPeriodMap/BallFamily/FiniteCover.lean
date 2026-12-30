/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.BallFamily
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.NegReflection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.FiniteClasses
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.LeftAction

/-!
# Finite covers by analytic theta families

At a nonzero principal level and for a CM type with at least two embeddings, finitely many
analytic theta families with a fixed period space cover the marked moduli points up to level
isomorphism. The family for each representative frame covers the points with that frame, with
as many ball coordinates as one less than the rank of the frame.

## Main results

* `TauCeti.ModuliPoint.exists_finite_analyticFamily_isLevelIso`: a finite set of analytic theta
  families reaches every marked moduli point up to isomorphism at a nonzero principal level.

## References

* The construction follows the finite signed-frame argument for
  `New.Variety.ModuliPoint.exists_finite_analyticFamily_isLevelIso` in
  `Lib/Shimura/IntegralModel/BallImmersion` of
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0).
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.ModuliPoint

open PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} [Fintype Φ]
  [Nontrivial Φ] {φ₀ : Φ} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {ι : Type*}
  (D : PELData E Φ φ₀ n)

private theorem exists_analyticFamily_with_frame (hcard : Fintype.card n = Fintype.card m + 1)
    (a : ModuliPoint Φ φ₀ n ι) :
    ∃ f : AnalyticFamily D (m → ℂ) (Φ → n → ℂ), f.frame = a.frame ∧
      ∀ b : ModuliPoint Φ φ₀ n ι, b.frame = a.frame →
        ∃ q ∈ f.domain ×ˢ Set.univ, f.point 0 q = b := by
  obtain ⟨β, hβ, hβ₀, hpos⟩ := isSignedFrame_iff.1 a.isSignedFrame
  have hH := hβ.isHermitian.map (φ₀ : E →+* ℂ) (complexEmbedding_complexConj E φ₀)
  obtain ⟨u, hu, hJ⟩ := a.isNegReflection.exists_eq_neg_val_reflection hH hβ₀
  have hu' : 0 < RCLike.re (star u ⬝ᵥ β.map φ₀ *ᵥ u) := by
    rw [RCLike.re_eq_complex_re]
    exact (Complex.pos_iff.mp hu).1
  obtain ⟨e, he, horth, -⟩ := hH.exists_linearEquiv_starConvex_positiveBall hu' hcard
  have hneg (d : m → ℂ) (hd : d ≠ 0) :
      RCLike.re (e.symm (0, d) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (0, d))) < 0 := by
    let w := star (e.symm (0, d))
    have hw : w ≠ 0 := star_ne_zero.mpr <| e.symm.map_ne_zero_iff.mpr fun hz ↦
      hd (congrArg Prod.snd hz)
    have hwu : star w ⬝ᵥ β.map φ₀ *ᵥ u = 0 := by simp only [w, star_star, horth]
    have huw : star u ⬝ᵥ β.map φ₀ *ᵥ w = 0 := by
      rw [← hH.star_dotProduct_mulVec_comm, hwu, star_zero]
    have hJw : a.reflection *ᵥ w = -w := by
      rw [hJ, neg_mulVec, unitaryGroupOf.reflection_mulVec_of_dotProduct_eq_zero hH u huw]
    have h := hβ₀.dotProduct_mulVec_pos hw
    rw [← mulVec_mulVec, hJw, mulVec_neg, dotProduct_neg, neg_pos] at h
    rw [RCLike.re_eq_complex_re]
    simpa only [w, star_star] using (Complex.neg_iff.mp h).1
  have hball : ((β.map φ₀).positiveBall e).Nonempty := by
    refine ⟨0, ?_⟩
    rwa [mem_positiveBall, ← he, e.symm_apply_apply, star_star]
  obtain ⟨f, hdom, hf, -, href⟩ := exists_analyticFamily_positiveBall D hβ hpos hneg hball
  refine ⟨f, hf, fun b hb ↦ ?_⟩
  obtain ⟨β', hβ', hβ'₀, hpos'⟩ := isSignedFrame_iff.1 b.isSignedFrame
  obtain ⟨φ₁, hφ₁⟩ := exists_ne φ₀
  have heq : β' = β := hβ.eq_of_posDef (hb ▸ hβ') (φ := φ₁) (J := 1)
    (by simpa only [Matrix.mul_one] using hpos φ₁ hφ₁)
    (by simpa only [Matrix.mul_one] using hpos' φ₁ hφ₁)
  refine f.exists_point_eq hH (fun d ↦ ?_) (by rw [hdom]) (fun d hd ↦ (href d hd).1)
    0 b (hb.trans hf.symm) (heq ▸ hβ'₀)
  rcases eq_or_ne d 0 with rfl | hd
  · simp [Prod.mk_zero_zero]
  · exact (hneg d hd).le

/-- For PEL data with a second CM embedding, a nonzero principal level, and ball coordinates
indexed by `m` with `#n = #m + 1`, finitely many analytic theta families contain representatives of
all marked moduli points at that level. Representatives are obtained from parameters in the
domains with zero initial marked vectors. -/
theorem exists_finite_analyticFamily_isLevelIso (𝔪 : Ideal (𝓞 E)) (h𝔪 : 𝔪 ≠ ⊥)
    (hcard : Fintype.card n = Fintype.card m + 1) :
    ∃ F : Set (AnalyticFamily D (m → ℂ) (Φ → n → ℂ)), F.Finite ∧
      ∀ a : ModuliPoint Φ φ₀ n ι,
        ∃ f ∈ F, ∃ q ∈ f.domain ×ˢ Set.univ, ∃ z : GL n E,
          IsLevelIso (similitudePrincipalLevel E n 𝔪) z a (f.point 0 q) := by
  let K := similitudePrincipalLevel E n 𝔪
  let rational := GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])
  let classOf (a : ModuliPoint Φ φ₀ n ι) := DoubleCoset.mk rational.range K a.frame
  let classes := Set.range classOf
  have hfinite := finite_doubleCosetMk_image_setOf_isSignedFrame (Φ := Φ) (φ₀ := φ₀)
    (FiniteAdeleRing.isOpen_principalLevel E n h𝔪)
  rw [← similitudePrincipalLevel_def] at hfinite
  have hclasses : classes.Finite := hfinite.subset fun _ ⟨a, ha⟩ ↦
    ⟨a.frame, ⟨a.reflection, a.isSignedFrame⟩, ha⟩
  have : Finite classes := hclasses.to_subtype
  have hreps (c : classes) : ∃ a : ModuliPoint Φ φ₀ n ι, classOf a = c.val := c.property
  choose reps hreps using hreps
  choose family hfamily using fun c : classes ↦ exists_analyticFamily_with_frame D hcard (reps c)
  refine ⟨Set.range family, Set.finite_range family, fun a ↦ ?_⟩
  let c : classes := ⟨classOf a, Set.mem_range_self a⟩
  have hclass : classOf a = classOf (reps c) := by simpa only [c] using (hreps c).symm
  obtain ⟨_, ⟨z, rfl⟩, k, hk, hframe⟩ := DoubleCoset.eq.1 hclass
  dsimp only [rational] at hframe
  let b := (z • a).act ⟨k, similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔪 hk⟩ 1
  have hb : b.frame = (reps c).frame := by
    simpa only [b, act_frame, smul_frame] using hframe.symm
  obtain ⟨q, hq, heq⟩ := (hfamily c).2 b hb
  refine ⟨family c, Set.mem_range_self c, q, hq, z, ?_⟩
  rw [heq]
  refine ⟨?_, by simp only [b, act_reflection, smul_reflection], fun i ↦ ?_⟩
  · have hmul : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame =
        b.frame * k⁻¹ := by
      rw [hb, hframe, mul_inv_cancel_right]
    rw [mul_assoc, hmul, inv_mul_cancel_left]
    exact K.inv_mem hk
  · simp [b, CMType.matrixAction_one]

end TauCeti.ModuliPoint
