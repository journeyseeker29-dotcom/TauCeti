/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.Neat

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Order.Filter.Cofinite
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Finite order of integral signed-frame automorphisms

Reduction to a finite level supplied by `TauCeti.eventually_isNeatLevel` shows that automorphisms
of a signed frame at an integral similitude level have finite order. Consequently, a level is neat
for signed frames when every rational subgroup obtained by conjugating the level is torsion-free.

## Main results

* `TauCeti.IsSignedFrame.isOfFinOrder_of_mem_similitudePrincipalLevel`: finite order of a
  signed-frame automorphism at a similitude principal level.
* `TauCeti.isNeatLevel_of_torsionFree_conj`: frame neatness from torsion-free rational levels.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- An automorphism of a signed frame whose conjugate belongs to a similitude principal level
has finite order. -/
theorem IsSignedFrame.isOfFinOrder_of_mem_similitudePrincipalLevel
    {x : GL n 𝔸ᶠ[E]} {J : Matrix n n ℂ} (hx : IsSignedFrame Φ φ₀ x J)
    {𝔑 : Ideal (𝓞 E)} {y : GL n E}
    (hlevel : x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈
      similitudePrincipalLevel E n 𝔑)
    (hfix : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J) :
    IsOfFinOrder y := by
  obtain ⟨v, hv⟩ := (eventually_isNeatLevel (Φ := Φ) (φ₀ := φ₀) (n := n)).exists
  have hNeat := hv v.asIdeal v.ne_bot le_rfl
  let frameChange : GL n E →* GL n 𝔸ᶠ[E] :=
    (MulAut.conj x⁻¹).toMonoidHom.comp (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]))
  have hlevel' : frameChange y ∈ similitudePrincipalLevel E n 𝔑 := by
    simpa [frameChange, MulAut.conj_apply] using hlevel
  obtain ⟨hGU, hprincipal⟩ := mem_similitudePrincipalLevel_iff.mp hlevel'
  have hint := principalLevel_mono E n le_top hprincipal
  rw [principalLevel_top] at hint
  obtain ⟨z, hz⟩ := MonoidHom.mem_range.mp hint
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have := finite_quotient_completedIdeal E v.ne_bot
  let reduce := GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (completedIdeal E v.asIdeal))
  obtain ⟨m, hm, hreduce⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (reduce z))
  have hlevelPow : frameChange (y ^ m) ∈ similitudePrincipalLevel E n v.asIdeal := by
    rw [map_pow]
    refine mem_similitudePrincipalLevel_iff.mpr ⟨pow_mem hGU m, ?_⟩
    rw [← hz, ← map_pow, principalLevel_eq_map_ker]
    exact Subgroup.mem_map_of_mem _ (show reduce (z ^ m) = 1 from (map_pow ..).trans hreduce)
  have hfixPow :
      (ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y)) ^ m • J = J :=
    MulAction.mem_stabilizer_iff.mp (pow_mem (MulAction.mem_stabilizer_iff.mpr hfix) m)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, (isNeatLevel_iff.mp hNeat).2 hx ?_ ?_⟩
  · simpa [frameChange, MulAut.conj_apply] using hlevelPow
  · simpa only [map_pow] using hfixPow

/-- A nonzero ideal defines a neat level for signed frames if its rational level subgroups are
all torsion-free. -/
theorem isNeatLevel_of_torsionFree_conj {𝔑 : Ideal (𝓞 E)} (h𝔑 : 𝔑 ≠ ⊥)
    (htorsion : ∀ x : GL n 𝔸ᶠ[E], IsMulTorsionFree ((similitudePrincipalLevel E n 𝔑).comap
      ((MulAut.conj x⁻¹).toMonoidHom.comp (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]))))) :
    IsNeatLevel Φ φ₀ n 𝔑 := by
  refine isNeatLevel_iff.mpr ⟨h𝔑, fun x J y hx hlevel hfix ↦ ?_⟩
  obtain ⟨m, hm, hy⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (hx.isOfFinOrder_of_mem_similitudePrincipalLevel hlevel hfix)
  have := htorsion x
  let yInLevel : (similitudePrincipalLevel E n 𝔑).comap
      ((MulAut.conj x⁻¹).toMonoidHom.comp (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]))) :=
    ⟨y, by simpa [Subgroup.mem_comap, MulAut.conj_apply] using hlevel⟩
  have hyInLevel : IsOfFinOrder yInLevel :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext hy⟩
  exact congrArg Subtype.val ((isOfFinOrder_iff_eq_one yInLevel).mp hyInLevel)

end TauCeti
