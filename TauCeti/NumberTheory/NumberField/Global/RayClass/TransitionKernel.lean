/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Product
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# The kernel of a transition map between ray class groups

Let `𝔪 ∣ 𝔫` be moduli of a number field `K`. The ray class exact sequences of `𝔫` and `𝔪`
(`TauCeti.NumberTheory.NumberField.Global.RayClass.Exact`) compare to give the kernel of the
transition map `classMap : Cl_𝔫 → Cl_𝔪`. By `classMap_eq_one_iff` it consists of the classes
`residueSignRayClass 𝔫 a` of the residue units and sign patterns `a` of `𝔫` that become trivial for
`𝔪`, and such a class is trivial exactly when `a` is the residue and sign pattern of an integer unit
congruent to one modulo `𝔪`. In other words

```text
1 → ker (A 𝔫 → A 𝔪) / (image of U_𝔪) → Cl_𝔫 → Cl_𝔪 → 1
```

is exact, where `A 𝔫 = (𝓞 K ⧸ 𝔫.finitePart)ˣ × (𝔫.infinitePart → ℤˣ)` and `U_𝔪` is
`unitsCongruenceSubgroup 𝔪`. When `𝔫` has no more real places than `𝔪`, the signs disappear and
the kernel is the image under `residueRayClass 𝔫` of the kernel of
`finiteUnitsMap : (𝓞 K ⧸ 𝔫.finitePart)ˣ → (𝓞 K ⧸ 𝔪.finitePart)ˣ`.

The second half of the file treats moduli `𝔪 ∣ 𝔫` with the same real places, where the finite part
of `𝔫` is the product `I · 𝔪₀` of an ideal `I` with the finite part `𝔪₀` of `𝔪`, the two being
coprime. By the Chinese remainder theorem `𝓞 K ⧸ I · 𝔪₀ ≅ 𝓞 K ⧸ I × 𝓞 K ⧸ 𝔪₀`, the kernel of
`finiteUnitsMap` is a copy of `(𝓞 K ⧸ I)ˣ`, and the sequence becomes

```text
1 → (𝓞 K ⧸ I)ˣ / (image of U_𝔪) → Cl_𝔫 → Cl_𝔪 → 1.
```

Its left map `coprimeResidueRayClass` sends the class of `u` to the ray class of the principal
ideal `(α)`, for any `α` in `𝓞 K` with `α ≡ 1 mod 𝔪₀` and `α ≡ u mod I` that is positive at the real
places of `𝔫`, and it is natural in `I`. For the moduli `𝔫 = pⁿ 𝔣` and `𝔪 = 𝔣` with `𝔣` prime to
`p` this is the unit kernel at level `n` of the ray class tower of `𝔣 p^∞`.

## Main definitions

* `TauCeti.GlobalNumberFields.coprimeResidueRayClass`: the homomorphism
  `(𝓞 K ⧸ I)ˣ →* RayClassGroup 𝔫` for `𝔫.finitePart = I * 𝔪.finitePart` with coprime factors.
* `TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerClassMap`: the induced isomorphism from
  `(𝓞 K ⧸ I)ˣ` modulo the image of `unitsCongruenceSubgroup 𝔪` onto the kernel of `classMap`, when
  `𝔪 ∣ 𝔫` have the same real places.

## Main results

* `TauCeti.GlobalNumberFields.residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one`: the class
  of a residue unit and sign pattern of `𝔫` that is trivial for `𝔪` is trivial exactly when it comes
  from an integer unit congruent to one modulo `𝔪`.
* `TauCeti.GlobalNumberFields.ker_classMap_eq_map_residueRayClass` and
  `TauCeti.GlobalNumberFields.ker_residueRayClass_inf_ker_finiteUnitsMap`: the descriptions of the
  kernel of `classMap` and of its trivial classes without signs, when every real place of `𝔫` is a
  real place of `𝔪`.
* `TauCeti.GlobalNumberFields.coprimeResidueRayClass_map_factor` and
  `TauCeti.GlobalNumberFields.exists_finiteUnitsMap_eq_one_and_map_factor_eq`: the left map on the
  reduction modulo `I` of a residue unit `a` of `𝔫` trivial modulo `𝔪₀` is `residueRayClass 𝔫 a`,
  and every unit modulo `I` is such a reduction.
* `TauCeti.GlobalNumberFields.range_coprimeResidueRayClass` and
  `TauCeti.GlobalNumberFields.ker_coprimeResidueRayClass`: exactness of the sequence of coprime
  moduli at `Cl_𝔫` and at `(𝓞 K ⧸ I)ˣ`, when `𝔪 ∣ 𝔫` have the same real places;
  exactness at `Cl_𝔪` is `classMap_surjective`.
* `TauCeti.GlobalNumberFields.idealClass_eq_coprimeResidueRayClass` and
  `exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq`: the left map on
  the class of `u` is the ray class of `(α)` for every `α ≡ 1 mod 𝔪₀` with `α ≡ u mod I` that is
  positive at the real places of `𝔫`, and such `α` exist, even totally positive.
* `TauCeti.GlobalNumberFields.classMap_coprimeResidueRayClass`: the left maps commute with the
  transition maps as `I` shrinks.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Theorem 1.7.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-! ### Exactness on the left of the kernel -/

/-- **Exactness on the left of the kernel of a transition map.** For `𝔪 ∣ 𝔫`, a residue unit of
`𝔫` reducing to one modulo `𝔪.finitePart`, with signs trivial at the real places of `𝔪`, has
trivial ray class exactly when it is the residue and sign pattern of an integer unit congruent to
one modulo `𝔪`. -/
theorem residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one (h : 𝔪 ∣ 𝔫)
    {a : (𝓞 K ⧸ 𝔫.finitePart)ˣ × (𝔫.infinitePart → ℤˣ)}
    (ha₁ : finiteUnitsMap (Modulus.dvd_iff.mp h).1 a.1 = 1)
    (ha₂ : ∀ w : 𝔫.infinitePart, w.val ∈ 𝔪.infinitePart → a.2 w = 1) :
    residueSignRayClass 𝔫 a = 1 ↔
      ∃ u ∈ unitsCongruenceSubgroup 𝔪, unitsResidueSignHom 𝔫 u = a := by
  rw [← MonoidHom.mem_ker, ker_residueSignRayClass]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_, hu⟩, fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
  subst hu
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker]
  refine Prod.ext ?_ (funext fun w ↦ ?_)
  · rw [← finiteUnitsMap_unitsResidueSignHom_fst (Modulus.dvd_iff.mp h).1, ha₁, Prod.fst_one]
  · exact (unitsResidueSignHom_snd_of_mem u ⟨w.val, (Modulus.dvd_iff.mp h).2 w.property⟩
      w.property).symm.trans (ha₂ _ w.property)

/-! ### Transition maps that add no real place -/

/-- The residue and signs for `𝔫` of an integer unit congruent to one modulo `𝔪`, when every real
place of `𝔫` is a real place of `𝔪`: the signs are trivial. -/
private theorem unitsResidueSignHom_of_mem_unitsCongruenceSubgroup
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) {u : (𝓞 K)ˣ} (hu : u ∈ unitsCongruenceSubgroup 𝔪) :
    unitsResidueSignHom 𝔫 u = (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* _) u, 1) := by
  rw [← ker_unitsResidueSignHom, MonoidHom.mem_ker] at hu
  refine Prod.ext (unitsResidueSignHom_fst 𝔫 u) (funext fun w ↦ ?_)
  exact (unitsResidueSignHom_snd_of_mem u w (hinf w.property)).trans
    (congrFun (congrArg Prod.snd hu) ⟨w.val, hinf w.property⟩)

/-- **The kernel of a transition map that adds no real place.** When `𝔪 ∣ 𝔫` and every real place
of `𝔫` is a real place of `𝔪`, the kernel of `classMap : Cl_𝔫 → Cl_𝔪` is the image under
`residueRayClass 𝔫` of the residue units of `𝔫` that reduce to one modulo `𝔪.finitePart`. -/
theorem ker_classMap_eq_map_residueRayClass (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) :
    (classMap h).ker =
      (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker.map (residueRayClass 𝔫) := by
  ext c
  rw [MonoidHom.mem_ker, classMap_eq_one_iff, Subgroup.mem_map]
  refine ⟨fun ⟨a, ha₁, ha₂, hac⟩ ↦ ⟨a.1, ha₁, ?_⟩, fun ⟨a, ha, hac⟩ ↦
    ⟨(a, 1), ha, fun _ _ ↦ rfl, (residueRayClass_apply 𝔫 a).symm.trans hac⟩⟩
  rw [residueRayClass_apply, ← hac]
  exact congrArg _ (Prod.ext rfl (funext fun w ↦ (ha₂ w (hinf w.property)).symm))

/-- **Exactness on the left for a transition map that adds no real place.** When `𝔪 ∣ 𝔫` and every
real place of `𝔫` is a real place of `𝔪`, the residue units of `𝔫` that reduce to one modulo
`𝔪.finitePart` and have trivial ray class are the residues of the integer units congruent to one
modulo `𝔪`. -/
theorem ker_residueRayClass_inf_ker_finiteUnitsMap (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) :
    (residueRayClass 𝔫).ker ⊓ (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker =
      (unitsCongruenceSubgroup 𝔪).map
        (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart)) := by
  ext a
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker, Subgroup.mem_map,
    residueRayClass_apply]
  constructor
  · rintro ⟨hac, ha⟩
    obtain ⟨u, hu, hua⟩ :=
      (residueSignRayClass_eq_one_iff_of_finiteUnitsMap_eq_one h (a := (a, 1)) ha (by simp)).mp hac
    exact ⟨u, hu, by rw [← unitsResidueSignHom_fst, hua]⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' := unitsResidueSignHom_of_mem_unitsCongruenceSubgroup hinf hu
    refine ⟨?_, ?_⟩
    · rw [← hu', ← MonoidHom.mem_ker, ker_residueSignRayClass]
      exact ⟨u, rfl⟩
    · rw [← unitsResidueSignHom_fst, finiteUnitsMap_unitsResidueSignHom_fst,
        (MonoidHom.mem_ker.mp ((ker_unitsResidueSignHom 𝔪).ge hu) :), Prod.fst_one]

/-! ### Coprime moduli: the Chinese remainder theorem -/

variable {I : Ideal (𝓞 K)}

/-- The ideal `I` in a decomposition `𝔫.finitePart = I * 𝔪.finitePart` is nonzero. -/
private theorem ne_bot_of_finitePart_eq_mul {𝔫 : Modulus K} {I : Ideal (𝓞 K)}
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) : I ≠ ⊥ := by
  intro hI
  exact 𝔫.finitePart_ne_bot (by rw [hfin, hI, Ideal.zero_eq_bot.symm, zero_mul])

/-- Reduction of residue units modulo an ideal `J` containing the finite part. -/
private noncomputable def reduceMod (𝔫 : Modulus K) {J : Ideal (𝓞 K)}
    (hJ : 𝔫.finitePart ≤ J) :
    (𝓞 K ⧸ 𝔫.finitePart)ˣ →* (𝓞 K ⧸ J)ˣ :=
  Units.map (Ideal.Quotient.factor hJ).toMonoidHom

private theorem coe_reduceMod {J : Ideal (𝓞 K)} (hJ : 𝔫.finitePart ≤ J)
    (a : (𝓞 K ⧸ 𝔫.finitePart)ˣ) :
    (reduceMod 𝔫 hJ a : 𝓞 K ⧸ J) = Ideal.Quotient.factor hJ a :=
  rfl

private theorem reduceMod_eq_finiteUnitsMap {𝔞 : Modulus K}
    (hJ : 𝔫.finitePart ≤ 𝔞.finitePart)
    (hd : 𝔞.finitePart ∣ 𝔫.finitePart) (a : (𝓞 K ⧸ 𝔫.finitePart)ˣ) :
    reduceMod 𝔫 hJ a = finiteUnitsMap hd a := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔫.finitePart)
  refine Units.ext ?_
  rw [coe_reduceMod, coe_finiteUnitsMap, ← hx, Ideal.Quotient.factor_mk]

/-- Transport of residue units along an equality of finite parts of two moduli. -/
private noncomputable def unitsCongrEq {𝔞 𝔟 : Modulus K} (h : 𝔞.finitePart = 𝔟.finitePart) :
    (𝓞 K ⧸ 𝔞.finitePart)ˣ ≃* (𝓞 K ⧸ 𝔟.finitePart)ˣ :=
  Units.mapEquiv (Ideal.quotEquivOfEq h).toMulEquiv

private theorem coe_unitsCongrEq {𝔞 𝔟 : Modulus K} (h : 𝔞.finitePart = 𝔟.finitePart)
    (a : (𝓞 K ⧸ 𝔞.finitePart)ˣ) :
    (unitsCongrEq h a : 𝓞 K ⧸ 𝔟.finitePart) = Ideal.quotEquivOfEq h a :=
  rfl

private theorem unitsCongrEq_unitsCongrEq_symm {𝔞 𝔟 : Modulus K}
    (h : 𝔞.finitePart = 𝔟.finitePart) (b : (𝓞 K ⧸ 𝔟.finitePart)ˣ) :
    unitsCongrEq h ((unitsCongrEq h).symm b) = b :=
  (unitsCongrEq h).apply_symm_apply b

/-- The finite part of `ofIdeal I hI * 𝔪` is `𝔫.finitePart`, for
`𝔫.finitePart = I * 𝔪.finitePart`. -/
private theorem finitePart_ofIdeal_mul (hfin : 𝔫.finitePart = I * 𝔪.finitePart) :
    (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin) * 𝔪).finitePart = 𝔫.finitePart := by
  rw [Modulus.mul_finitePart, hfin]
  rfl

/-- The units modulo `I` as residue units of `ofIdeal I hI`. -/
private noncomputable def unitsOfIdeal (hI : I ≠ ⊥) :
    (𝓞 K ⧸ I)ˣ ≃* (𝓞 K ⧸ (Modulus.ofIdeal I hI).finitePart)ˣ :=
  Units.mapEquiv (Ideal.quotEquivOfEq (Modulus.ofIdeal_finitePart I hI).symm).toMulEquiv

private theorem coe_unitsOfIdeal (hI : I ≠ ⊥) (u : (𝓞 K ⧸ I)ˣ) :
    (unitsOfIdeal hI u : 𝓞 K ⧸ (Modulus.ofIdeal I hI).finitePart) =
      Ideal.quotEquivOfEq (Modulus.ofIdeal_finitePart I hI).symm u :=
  rfl

private theorem coe_unitsOfIdeal_symm (hI : I ≠ ⊥)
    (a : (𝓞 K ⧸ (Modulus.ofIdeal I hI).finitePart)ˣ) :
    ((unitsOfIdeal (I := I) hI).symm a : 𝓞 K ⧸ I) =
      Ideal.quotEquivOfEq (Modulus.ofIdeal_finitePart I hI) a :=
  rfl

/-- The residue unit of `𝔫` that reduces to `u` modulo `I` and to one modulo `𝔪.finitePart`, for
`𝔫.finitePart = I * 𝔪.finitePart` with coprime factors: the extension by one of
`IsCoprime.extendResidueUnit`, transported along the equality of finite parts. -/
private noncomputable def extendResidueUnitOfEq (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) : (𝓞 K ⧸ I)ˣ →* (𝓞 K ⧸ 𝔫.finitePart)ˣ :=
  (unitsCongrEq (finitePart_ofIdeal_mul hfin)).toMonoidHom.comp
    ((IsCoprime.extendResidueUnit (𝔮 := Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin))
      (𝔣 := 𝔪) ((Modulus.ofIdeal_finitePart I _).symm ▸ hcop)).comp
      (unitsOfIdeal (ne_bot_of_finitePart_eq_mul hfin)).toMonoidHom)

private theorem extendResidueUnitOfEq_apply (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    extendResidueUnitOfEq hfin hcop u =
      unitsCongrEq (finitePart_ofIdeal_mul hfin)
        (IsCoprime.extendResidueUnit (𝔮 := Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin))
          (𝔣 := 𝔪) ((Modulus.ofIdeal_finitePart I _).symm ▸ hcop)
          (unitsOfIdeal (ne_bot_of_finitePart_eq_mul hfin) u)) :=
  rfl

/-- Transport along an equality of finite parts commutes with reduction modulo a third ideal. -/
private theorem reduceMod_unitsCongrEq {𝔞 𝔟 : Modulus K} {J : Ideal (𝓞 K)}
    (h : 𝔞.finitePart = 𝔟.finitePart) (hJ : 𝔟.finitePart ≤ J)
    (hJ' : 𝔞.finitePart ≤ J)
    (a : (𝓞 K ⧸ 𝔞.finitePart)ˣ) :
    reduceMod 𝔟 hJ (unitsCongrEq h a) = reduceMod 𝔞 hJ' a := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔞.finitePart)
  refine Units.ext ?_
  rw [coe_reduceMod, coe_reduceMod, coe_unitsCongrEq, ← hx, Ideal.quotEquivOfEq_mk,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

private theorem finiteUnitsMap_unitsCongrEq {𝔞 𝔟 𝔠 : Modulus K}
    (h : 𝔞.finitePart = 𝔟.finitePart) (ha : 𝔠.finitePart ∣ 𝔞.finitePart)
    (hb : 𝔠.finitePart ∣ 𝔟.finitePart) (a : (𝓞 K ⧸ 𝔞.finitePart)ˣ) :
    finiteUnitsMap hb (unitsCongrEq h a) = finiteUnitsMap ha a := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔞.finitePart)
  refine Units.ext ?_
  rw [coe_finiteUnitsMap, coe_finiteUnitsMap, coe_unitsCongrEq, ← hx, Ideal.quotEquivOfEq_mk,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

private theorem dvd_ofIdeal_mul_left (hfin : 𝔫.finitePart = I * 𝔪.finitePart) :
    (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin)).finitePart ∣
      (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin) * 𝔪).finitePart :=
  (Modulus.dvd_iff.mp
    ((Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin)).dvd_mul_right 𝔪)).1

private theorem dvd_ofIdeal_mul_right (hfin : 𝔫.finitePart = I * 𝔪.finitePart) :
    𝔪.finitePart ∣
      (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin) * 𝔪).finitePart :=
  (Modulus.dvd_iff.mp
    (𝔪.dvd_mul_left (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin)))).1

private theorem finitePart_ofIdeal_mul_le (hfin : 𝔫.finitePart = I * 𝔪.finitePart) :
    (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin) * 𝔪).finitePart ≤ I :=
  (finitePart_ofIdeal_mul hfin).le.trans (hfin.trans_le Ideal.mul_le_left)

private theorem finiteUnitsMap_extendResidueUnitOfEq (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    finiteUnitsMap (Dvd.intro_left I hfin.symm) (extendResidueUnitOfEq hfin hcop u) = 1 := by
  rw [extendResidueUnitOfEq_apply,
    finiteUnitsMap_unitsCongrEq (finitePart_ofIdeal_mul hfin) (dvd_ofIdeal_mul_right hfin)]
  exact IsCoprime.finiteUnitsMap_extendResidueUnit_right _ _

private theorem reduceMod_extendResidueUnitOfEq (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    reduceMod 𝔫 (hfin.trans_le Ideal.mul_le_left) (extendResidueUnitOfEq hfin hcop u) = u := by
  rw [extendResidueUnitOfEq_apply]
  refine (reduceMod_unitsCongrEq (finitePart_ofIdeal_mul hfin) _
    (finitePart_ofIdeal_mul_le hfin) _).trans ?_
  refine (reduceMod_eq_finiteUnitsMap
    (𝔞 := Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin)) _
    (dvd_ofIdeal_mul_left hfin) _).trans ?_
  refine (IsCoprime.finiteUnitsMap_extendResidueUnit_left _ _).trans ?_
  refine Units.ext ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ I)
  rw [coe_unitsOfIdeal, ← hx, Ideal.quotEquivOfEq_mk]
  congr 1

/-- A residue unit of `𝔫` is determined by its reductions modulo `I` and modulo
`𝔪.finitePart`. -/
private theorem eq_extendResidueUnitOfEq (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) {a : (𝓞 K ⧸ 𝔫.finitePart)ˣ}
    (ha : finiteUnitsMap (Dvd.intro_left I hfin.symm) a = 1) :
    a = extendResidueUnitOfEq hfin hcop
      (Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a) := by
  have hb := unitsCongrEq_unitsCongrEq_symm (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin) a
  have key : (unitsCongrEq (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin)).symm a =
      IsCoprime.extendResidueUnit (𝔮 := Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin))
        (𝔣 := 𝔪) ((Modulus.ofIdeal_finitePart I _).symm ▸ hcop)
        (unitsOfIdeal (ne_bot_of_finitePart_eq_mul hfin)
          (reduceMod 𝔫 (hfin.trans_le Ideal.mul_le_left) a)) := by
    rw [IsCoprime.eq_extendResidueUnit_iff]
    constructor
    · have h1 := reduceMod_unitsCongrEq
        (J := (Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin)).finitePart)
        (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin)
        (hfin.trans_le Ideal.mul_le_left) (finitePart_ofIdeal_mul_le hfin)
        ((unitsCongrEq (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin)).symm a)
      rw [hb] at h1
      refine (reduceMod_eq_finiteUnitsMap
        (𝔞 := Modulus.ofIdeal I (ne_bot_of_finitePart_eq_mul hfin))
        (Ideal.le_of_dvd (dvd_ofIdeal_mul_left hfin))
        (dvd_ofIdeal_mul_left hfin) _).symm.trans ?_
      refine h1.symm.trans ?_
      refine Units.ext ?_
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
        (reduceMod 𝔫 (hfin.trans_le Ideal.mul_le_left) a : 𝓞 K ⧸ I)
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔫.finitePart)
      have hxy : (Ideal.Quotient.mk I) y = (Ideal.Quotient.mk I) x := by
        rw [← Ideal.Quotient.factor_mk (hfin.trans_le Ideal.mul_le_left), hy, hx, coe_reduceMod]
      rw [coe_reduceMod, ← hy, Ideal.Quotient.factor_mk, coe_unitsOfIdeal, ← hx,
        Ideal.quotEquivOfEq_mk]
      exact congrArg (Ideal.quotEquivOfEq
        (Modulus.ofIdeal_finitePart I (ne_bot_of_finitePart_eq_mul hfin)).symm) hxy
    · have h2 := finiteUnitsMap_unitsCongrEq (𝔠 := 𝔪)
        (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin) (dvd_ofIdeal_mul_right hfin)
        (Dvd.intro_left I hfin.symm)
        ((unitsCongrEq (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin)).symm a)
      rw [hb] at h2
      rw [← h2]
      exact ha
  calc a = unitsCongrEq (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin)
        ((unitsCongrEq (finitePart_ofIdeal_mul (𝔪 := 𝔪) hfin)).symm a) := hb.symm
    _ = extendResidueUnitOfEq hfin hcop
        (Units.map
          (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a) := by
      rw [key, extendResidueUnitOfEq_apply]
      rfl

/-- **The Chinese remainder theorem for the kernel of reduction of residue units.** If the finite
part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two being coprime, every unit
modulo `I` is the reduction of a residue unit of `𝔫` that reduces to one modulo `𝔪.finitePart`. -/
theorem exists_finiteUnitsMap_eq_one_and_map_factor_eq (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    ∃ a : (𝓞 K ⧸ 𝔫.finitePart)ˣ, finiteUnitsMap (Dvd.intro_left I hfin.symm) a = 1 ∧
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a = u :=
  ⟨extendResidueUnitOfEq hfin hcop u, finiteUnitsMap_extendResidueUnitOfEq hfin hcop u,
    reduceMod_extendResidueUnitOfEq hfin hcop u⟩

/-! ### Coprime moduli: the exact sequence -/

/-- **The ray class of a residue unit modulo a coprime factor of the modulus.** Let the finite part
of `𝔫` be the product of an ideal `I` and the finite part of `𝔪`, the two being coprime. The class
of a unit `u` modulo `I` is `residueRayClass 𝔫` at the residue unit of `𝔫` that reduces to `u`
modulo `I` and to one modulo `𝔪.finitePart` (`coprimeResidueRayClass_map_factor`): the ray class of
`(α)` for any `α ≡ u mod I` with `α ≡ 1 mod 𝔪.finitePart` that is positive at the real places of `𝔫`
(`idealClass_eq_coprimeResidueRayClass`). -/
noncomputable def coprimeResidueRayClass (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) : (𝓞 K ⧸ I)ˣ →* RayClassGroup 𝔫 :=
  (residueRayClass 𝔫).comp (extendResidueUnitOfEq hfin hcop)

/-- On the reduction modulo `I` of a residue unit `a` of `𝔫` that reduces to one modulo
`𝔪.finitePart`, `coprimeResidueRayClass` is the class `residueRayClass 𝔫 a`. Every unit modulo `I`
is such a reduction (`exists_finiteUnitsMap_eq_one_and_map_factor_eq`), so this determines
`coprimeResidueRayClass`. -/
theorem coprimeResidueRayClass_map_factor (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) {a : (𝓞 K ⧸ 𝔫.finitePart)ˣ}
    (ha : finiteUnitsMap (Dvd.intro_left I hfin.symm) a = 1) :
    coprimeResidueRayClass hfin hcop
        (Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a) =
      residueRayClass 𝔫 a := by
  rw [coprimeResidueRayClass, MonoidHom.comp_apply, ← eq_extendResidueUnitOfEq hfin hcop ha]

/-- **Exactness at the ray class group of the larger modulus.** When `𝔪 ∣ 𝔫` have the same real
places and the finite part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two being
coprime, the image of `coprimeResidueRayClass` is the kernel of `classMap : Cl_𝔫 → Cl_𝔪`. -/
theorem range_coprimeResidueRayClass (h : 𝔪 ∣ 𝔫) (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart) :
    (coprimeResidueRayClass hfin hcop).range = (classMap h).ker := by
  rw [ker_classMap_eq_map_residueRayClass h hinf]
  ext c
  rw [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin hcop u
    exact ⟨a, ha, (coprimeResidueRayClass_map_factor hfin hcop ha).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, coprimeResidueRayClass_map_factor hfin hcop ha⟩

/-- **Exactness at the units modulo the coprime factor.** When `𝔪 ∣ 𝔫` have the same real places
and the finite part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two being coprime,
the kernel of `coprimeResidueRayClass` is the image in `(𝓞 K ⧸ I)ˣ` of the integer units congruent
to one modulo `𝔪`. -/
theorem ker_coprimeResidueRayClass (h : 𝔪 ∣ 𝔫) (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart) :
    (coprimeResidueRayClass hfin hcop).ker =
      (unitsCongruenceSubgroup 𝔪).map (Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I)) := by
  have key := ker_residueRayClass_inf_ker_finiteUnitsMap h hinf
  have hfactor (v : (𝓞 K)ˣ) : Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I) v =
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom
        (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart) v) :=
    Units.ext (by simp)
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro hu
    obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin hcop u
    rw [coprimeResidueRayClass_map_factor hfin hcop ha] at hu
    obtain ⟨v, hv, rfl⟩ := key.le ⟨hu, ha⟩
    exact ⟨v, hv, hfactor v⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv₁, hv₂⟩ := key.ge (Subgroup.mem_map_of_mem _ hv)
    rw [hfactor, coprimeResidueRayClass_map_factor hfin hcop hv₂]
    exact hv₁

/-- **The unit kernel of a transition map between coprime moduli.** When `𝔪 ∣ 𝔫` have the same
real places and the finite part of `𝔫` is the product of `I` and the finite part of `𝔪`, the two
being coprime, `coprimeResidueRayClass` identifies `(𝓞 K ⧸ I)ˣ` modulo the image of the integer
units congruent to one modulo `𝔪` with the kernel of `classMap : Cl_𝔫 → Cl_𝔪`. -/
noncomputable def residueUnitsQuotientEquivKerClassMap (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) :
    (𝓞 K ⧸ I)ˣ ⧸
        (unitsCongruenceSubgroup 𝔪).map (Units.map (Ideal.Quotient.mk I : 𝓞 K →* 𝓞 K ⧸ I)) ≃*
      (classMap h).ker :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_coprimeResidueRayClass h hinf hfin hcop).symm).trans
    (QuotientGroup.quotientKerEquivRange (coprimeResidueRayClass hfin hcop))).trans
    (MulEquiv.subgroupCongr (range_coprimeResidueRayClass h hinf hfin hcop))

/-- `residueUnitsQuotientEquivKerClassMap` sends the coset of `u` to
`coprimeResidueRayClass hfin hcop u`. -/
@[simp]
theorem coe_residueUnitsQuotientEquivKerClassMap_mk (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) (hfin : 𝔫.finitePart = I * 𝔪.finitePart)
    (hcop : IsCoprime I 𝔪.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    (residueUnitsQuotientEquivKerClassMap h hinf hfin hcop u : RayClassGroup 𝔫) =
      coprimeResidueRayClass hfin hcop u := by
  simp [residueUnitsQuotientEquivKerClassMap]

/-- **The left maps commute with the transition maps.** Let `I' ≤ I` be ideals coprime to the
finite part of `𝔪`, and `𝔫 ∣ 𝔫'` moduli with finite parts `I · 𝔪.finitePart` and
`I' · 𝔪.finitePart`. Then `classMap : Cl_𝔫' → Cl_𝔫` carries the class of a unit modulo `I'` to the
class of its reduction modulo `I`. -/
theorem classMap_coprimeResidueRayClass {𝔫' : Modulus K} {I' : Ideal (𝓞 K)} (h : 𝔫 ∣ 𝔫')
    (hI : I' ≤ I) (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart)
    (hfin' : 𝔫'.finitePart = I' * 𝔪.finitePart) (hcop' : IsCoprime I' 𝔪.finitePart)
    (u : (𝓞 K ⧸ I')ˣ) :
    classMap h (coprimeResidueRayClass hfin' hcop' u) =
      coprimeResidueRayClass hfin hcop (Units.map (Ideal.Quotient.factor hI).toMonoidHom u) := by
  obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin' hcop' u
  have ha' : finiteUnitsMap (Dvd.intro_left I hfin.symm)
      (finiteUnitsMap (Modulus.dvd_iff.mp h).1 a) = 1 := by
    rw [← MonoidHom.comp_apply, finiteUnitsMap_comp_finiteUnitsMap]
    exact ha
  have hfactor : Units.map (Ideal.Quotient.factor hI).toMonoidHom
      (Units.map (Ideal.Quotient.factor (hfin'.trans_le Ideal.mul_le_left)).toMonoidHom a) =
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom
        (finiteUnitsMap (Modulus.dvd_iff.mp h).1 a) :=
    Units.ext (by simp [Ideal.Quotient.factor_comp_apply])
  rw [coprimeResidueRayClass_map_factor hfin' hcop' ha, hfactor,
    coprimeResidueRayClass_map_factor hfin hcop ha', classMap_residueRayClass]

/-! ### Coprime moduli: the left map on principal ideals -/

/-- **Generators with a prescribed residue exist.** If the finite part of `𝔫` is the product of `I`
and the finite part of `𝔪`, the two being coprime, every unit `u` modulo `I` is the residue of some
totally positive `α` in `𝓞 K` congruent to one modulo `𝔪.finitePart` and generating a nonzero ideal
prime to `𝔫`. -/
theorem exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart)
    (u : (𝓞 K ⧸ I)ˣ) :
    ∃ (J : integralIdealsPrimeTo 𝔫) (α : 𝓞 K), (J : Ideal (𝓞 K)) = Ideal.span {α} ∧
      IsTotallyPositive (α : K) ∧ α - 1 ∈ 𝔪.finitePart ∧ Ideal.Quotient.mk I α = u := by
  obtain ⟨a, ha, rfl⟩ := exists_finiteUnitsMap_eq_one_and_map_factor_eq hfin hcop u
  -- A nonzero totally positive representative of `a`.
  obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (a : 𝓞 K ⧸ 𝔫.finitePart)
  obtain ⟨α, hα0, hαβ, hpos⟩ := exists_isTotallyPositive_sub_mem 𝔫.finitePart_ne_bot β
  have hα : Ideal.Quotient.mk 𝔫.finitePart α = a := (Ideal.Quotient.eq.mpr hαβ).trans hβ
  have hprime : 𝔫.IsCoprimeTo (Ideal.span {α}) :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨by rwa [Ne, Ideal.span_singleton_eq_bot],
      Ideal.Quotient.isUnit_mk_iff.mp (hα ▸ a.isUnit)⟩
  refine ⟨⟨_, Modulus.mem_integralIdealsPrimeTo.mpr hprime⟩, α, rfl, hpos, ?_, ?_⟩
  · exact (finiteUnitsMap_eq_one_iff_sub_one_mem _ hα.symm).mp ha
  · simp [← hα]

/-- **The left map is the ray class of a principal ideal.** Let the finite part of `𝔫` be the
product of `I` and the finite part of `𝔪`, the two being coprime. If an integral ideal prime to `𝔫`
is generated by `α ≡ 1 mod 𝔪.finitePart`, positive at the real places of `𝔫`, its ray class is
`coprimeResidueRayClass` at the residue of `α` modulo `I`. In particular that class depends only on
the residue. -/
theorem idealClass_eq_coprimeResidueRayClass
    (hfin : 𝔫.finitePart = I * 𝔪.finitePart) (hcop : IsCoprime I 𝔪.finitePart)
    {J : integralIdealsPrimeTo 𝔫} {α : 𝓞 K} (hJ : (J : Ideal (𝓞 K)) = Ideal.span {α})
    (hpos : ∀ w ∈ 𝔫.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (α : K))
    (hα : α - 1 ∈ 𝔪.finitePart) {u : (𝓞 K ⧸ I)ˣ} (hu : Ideal.Quotient.mk I α = u) :
    idealClass 𝔫 J = coprimeResidueRayClass hfin hcop u := by
  -- The residue of `α` modulo `𝔫.finitePart` is a unit `a`, trivial modulo `𝔪.finitePart`.
  have hunit : IsUnit (Ideal.Quotient.mk 𝔫.finitePart α) := by
    rw [Ideal.Quotient.isUnit_mk_iff, ← hJ]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp J.property)).2
  have ha : finiteUnitsMap (Dvd.intro_left I hfin.symm) hunit.unit = 1 :=
    (finiteUnitsMap_eq_one_iff_sub_one_mem _ hunit.unit_spec).mpr hα
  have hu' : Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom
      hunit.unit = u :=
    Units.ext (by
      rw [Units.coe_map, hunit.unit_spec]
      exact (Ideal.Quotient.factor_mk _ α).trans hu)
  rw [idealClass_eq_residueRayClass hJ hpos hunit.unit_spec.symm,
    ← coprimeResidueRayClass_map_factor hfin hcop ha, hu']

end TauCeti.GlobalNumberFields
