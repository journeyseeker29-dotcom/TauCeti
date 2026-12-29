/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.RingTheory.FittingIdeal.ValuationRing
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Localization

/-!
# The absolute norm of the zeroth Fitting ideal

The zeroth Fitting ideal is multiplicative in short exact sequences over a Prüfer domain
when the quotient is finitely presented. Over an infinite Dedekind domain, its absolute norm
is the cardinality of a finitely generated module, with both sides zero for an infinite module.
This relates the cardinality in the sublattice index formula to the local module lengths.

## Main results

* `TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain`: multiplicativity in short
  exact sequences, proved by localizing at each maximal ideal and applying
  `TauCeti.fittingIdeal_eq_mul_of_exact_of_finitePresentation`.
* `TauCeti.absNorm_fittingIdeal_zero_eq_natCard`: the absolute norm of the zeroth Fitting
  ideal of a finitely generated module over an infinite Dedekind domain equals its cardinality.
-/

public section

namespace TauCeti

open Function LinearMap Submodule

/-- Over a Prüfer domain, the zeroth Fitting ideal is multiplicative in a short exact sequence
of finite modules with finitely presented quotient. -/
theorem fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain {R A B C : Type*}
    [CommRing R] [IsDomain R] [IsPruferDomain R]
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module.FinitePresentation R C]
    {i : A →ₗ[R] B} {q : B →ₗ[R] C} (hi : Injective i) (hq : Surjective q)
    (hiq : Exact i q) :
    fittingIdeal R B 0 = fittingIdeal R A 0 * fittingIdeal R C 0 := by
  refine Ideal.eq_of_localization_maximal fun P hP ↦ ?_
  let : P.IsMaximal := hP
  let S := Localization.AtPrime P
  have h := fittingIdeal_eq_mul_of_exact_of_finitePresentation
    (i := i.baseChange S) (q := q.baseChange S)
    (Module.Flat.lTensor_preserves_injective_linearMap i hi) (q.baseChange_surjective S hq)
    (Module.Flat.lTensor_exact S hiq)
  simpa only [fittingIdeal_baseChange, Ideal.map_mul] using h

/-- Over an infinite Dedekind domain, the absolute norm of the zeroth Fitting ideal of a
finitely generated module equals its cardinality, interpreted as zero for an infinite module. -/
theorem absNorm_fittingIdeal_zero_eq_natCard {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (fittingIdeal R M 0).absNorm = Nat.card M := by
  suffices h : ∀ N : Submodule R M, (fittingIdeal R N 0).absNorm = Nat.card N by
    simpa only [fittingIdeal_congr (topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M) 0,
      Nat.card_congr (topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).toEquiv] using h ⊤
  intro N
  refine fg_sup_span_induction (motive := fun Q _ ↦ (fittingIdeal R Q 0).absNorm = Nat.card Q)
    ?_ (fun N x _ ih ↦ ?_) N (isNoetherian_def.mp inferInstance N)
  · rw [fittingIdeal_zero_eq_top_iff.mpr inferInstance, Ideal.absNorm_top,
      Nat.card_of_subsingleton 0]
  -- Adjoining one generator gives a cyclic quotient of the larger submodule.
  let P := N ⊔ R ∙ x
  let i : N →ₗ[R] P := inclusion le_sup_left
  have hi : Injective i := inclusion_injective _
  let Q := range i
  let xP : P := ⟨x, mem_sup_right (mem_span_singleton_self x)⟩
  let g := toSpanSingleton R (P ⧸ Q) (Q.mkQ xP)
  have hg : Surjective g := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Q.mkQ_surjective y
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp hy
    obtain ⟨r, hr⟩ := mem_span_singleton.mp hb
    let aP := i ⟨a, ha⟩
    have he : (⟨y, hy⟩ : P) = aP + r • xP := by
      apply Subtype.ext
      simpa only [Submodule.coe_add, Submodule.coe_smul, aP, i, coe_inclusion, xP,
        Subtype.coe_mk, hr]
        using hab.symm
    have ha₀ : Q.mkQ aP = 0 := (Quotient.mk_eq_zero Q).mpr ⟨⟨a, ha⟩, rfl⟩
    refine ⟨r, ?_⟩
    change toSpanSingleton R (P ⧸ Q) (Q.mkQ xP) r = Q.mkQ ⟨y, hy⟩
    rw [toSpanSingleton_apply, he, map_add, ha₀, zero_add, map_smul]
  have hQ : (fittingIdeal R (P ⧸ Q) 0).absNorm = Nat.card (P ⧸ Q) := by
    let e := g.quotKerEquivOfSurjective hg
    rw [← fittingIdeal_congr e 0, fittingIdeal_quotient_zero, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr e.toEquiv
  have hex : Exact i Q.mkQ := exact_iff.mpr (ker_mkQ Q)
  have := Module.finitePresentation_of_finite R (P ⧸ Q)
  change (fittingIdeal R P 0).absNorm = Nat.card P
  rw [fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain hi Q.mkQ_surjective hex, map_mul, ih, hQ]
  have hcard : Nat.card N = Nat.card Q.toAddSubgroup :=
    Nat.card_congr (LinearEquiv.ofInjective i hi).toEquiv
  calc
    Nat.card N * Nat.card (P ⧸ Q) = Nat.card Q.toAddSubgroup * Q.toAddSubgroup.index := by
      rw [← cardQuot_apply, cardQuot, hcard]
    _ = Nat.card P := AddSubgroup.card_mul_index _

end TauCeti
