/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Module.ZMod.Dual
import Mathlib.LinearAlgebra.FreeModule.ModN
import TauCeti.Algebra.Group.Torsion

/-!
# Relative indices under cyclic-valued pairings

Under a biadditive pairing into `ZMod n`, suppose a subgroup `U` pairs to zero with every
point common to `H` and `K`. Adjoining `U` to the annihilator of `K` changes that annihilator
by an index dividing `[K : H ∩ K]`. This is the subgroup comparison used for orthogonal local
conditions in finite Tate pairings. The character count uses the factorization through `ModN`
from `TauCeti.natCard_addMonoidHom_zmod_le`.

## Main results

* `TauCeti.natCard_addMonoidHom_zmod_dvd`: the number of additive homomorphisms from `M` to
  `ZMod n` divides `Nat.card M`.
* `AddMonoidHom.relIndex_sup_ker_dvd_of_orthogonal_zmod`: the relative-index divisibility for
  a subgroup orthogonal to `H ∩ K`.
-/

public section

namespace TauCeti

/-- The order of the group of homomorphisms to `ZMod n` divides the order of the source.
Both orders are taken as `Nat.card`, which is zero for an infinite group. -/
theorem natCard_addMonoidHom_zmod_dvd (n : ℕ) (M : Type*) [AddCommGroup M] :
    Nat.card (M →+ ZMod n) ∣ Nat.card M := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases finite_or_infinite M with _ | _
    · let : Unique (M →+ ZMod 0) := uniqueOfSubsingleton 0
      rw [Nat.card_unique]
      exact one_dvd _
    · rw [Nat.card_eq_zero_of_infinite (α := M)]
      exact dvd_zero _
  · let : NeZero n := ⟨hn⟩
    rw [Nat.card_congr ((Equiv.subtypeUnivEquiv fun f x ↦
      ZModModule.char_nsmul_eq_zero n (f x)).symm.trans ModN.liftEquiv.symm),
      natCard_addMonoidHom_zmod (ZModModule.char_nsmul_eq_zero n)]
    exact (LinearMap.range (LinearMap.lsmul ℤ M n)).toAddSubgroup.index_dvd_card

end TauCeti

namespace AddMonoidHom

/-- If `U` pairs to zero with `H ∩ K`, the index of the annihilator of `K` in its sum with `U`
divides `[K : H ∩ K]`. -/
theorem relIndex_sup_ker_dvd_of_orthogonal_zmod {n : ℕ} {M N : Type*}
    [AddGroup M] [AddCommGroup N] (e : M →+ N →+ ZMod n)
    {H K : AddSubgroup N} {U : AddSubgroup M}
    (hU : ∀ a ∈ U, ∀ b : K, (b : N) ∈ H → e a b = 0) :
    (e.compl₂ K.subtype).ker.relIndex (U ⊔ (e.compl₂ K.subtype).ker) ∣ H.relIndex K := by
  let f := e.compl₂ K.subtype
  let L := H.addSubgroupOf K
  let D := (domRestrictHom L (ZMod n)).ker
  have himage : U.map f ≤ D := by
    rw [AddSubgroup.map_le_iff_le_comap]
    intro a ha
    change (domRestrictHom L (ZMod n)) (f a) = 0
    ext b
    exact hU a ha b.val b.property
  change f.ker.relIndex (U ⊔ f.ker) ∣ H.relIndex K
  rw [AddSubgroup.relIndex_sup_right, AddSubgroup.relIndex_ker]
  refine (AddSubgroup.card_dvd_of_le himage).trans ?_
  rw [Nat.card_congr (domRestrictHomKerEquiv (ZMod n) L).toEquiv]
  exact TauCeti.natCard_addMonoidHom_zmod_dvd n (K ⧸ L)

end AddMonoidHom
