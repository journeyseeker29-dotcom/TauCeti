/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.RelationValue

/-!
# Joint evaluation in first continuous cohomology

The values of a continuous cocycle at two elements of the acting monoid give an invariant of
its class in `H¹` after quotienting pairs of values by pairs of coboundary values. Both entries
of a coboundary pair come from the same coefficient. This keeps track of which values at the
second element are possible when the value at the first one is prescribed.

## Main definitions

* `TauCeti.ContCohomology.H1.jointEval`: joint evaluation at two elements, modulo the image
  of the corresponding pair of coboundary evaluations.

## Main results

* `TauCeti.ContCohomology.H1.jointEval_mk`: a cocycle gives the class of its pair of values.
* `TauCeti.ContCohomology.H1.jointEval_eq_mk_zero_iff`: if the first element `γ` acts on the
  coefficients by a scalar `ζ` with `ζ - 1` a unit, the joint value has exactly one
  representative of the form `(0, w)`, with `w` the normalised value at the second element.
-/

public section

namespace TauCeti.ContCohomology

section JointEvaluation

variable {G M : Type*} [Monoid G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

local notation "ev" => Pi.evalAddMonoidHom (fun _ : G ↦ M)

/-- Evaluate a first cohomology class at `g` and `h` in the quotient of `M × M` by the image of
`m ↦ (g • m - m, h • m - m)`. -/
def H1.jointEval (g h : G) : H1 G M →+ (M × M) ⧸ (((ev g).prod (ev h)).comp (d0 G M)).range :=
  QuotientAddGroup.lift ((B1 G M).addSubgroupOf (Z1 G M))
    ((QuotientAddGroup.mk' _).comp (((ev g).prod (ev h)).comp (Z1 G M).subtype)) <| by
    rintro ⟨z, hz⟩ hb
    obtain ⟨m, hm⟩ := mem_B1_iff.mp hb
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      AddMonoidHom.prod_apply, Pi.evalAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
    exact ⟨m, Prod.ext (by simpa using hm g) (by simpa using hm h)⟩

/-- The joint value of a continuous cocycle class is represented by the two cocycle values. -/
@[simp]
theorem H1.jointEval_mk (g h : G) (z : Z1 G M) :
    H1.jointEval g h (z : H1 G M) = QuotientAddGroup.mk ((z : G → M) g, (z : G → M) h) := by
  simp [H1.jointEval]

end JointEvaluation

section Normalized

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {O : Type*} [CommRing O] [Module O M] [SMulCommClass G O M] [ContinuousConstSMul O M]
  {γ : G} {ζ : O}

/-- If `γ` acts by the scalar `ζ` and `ζ - 1` is a unit, the representative of the joint value
with first coordinate zero has second coordinate `H1.normalizedValue hζ g x`. -/
theorem H1.jointEval_eq_mk_zero_iff (hζ : ∀ m : M, γ • m = ζ • m) (hu : IsUnit (ζ - 1))
    (g : G) (x : H1 G M) (w : M) :
    H1.jointEval γ g x = QuotientAddGroup.mk (0, w) ↔ w = H1.normalizedValue hζ g x := by
  have hbij := bijective_smul_sub_of_smul_eq hζ hu
  obtain ⟨z, ⟨hzClass, hzZero⟩, _⟩ := H1.existsUnique_apply_eq_zero hbij x
  rw [← hzClass, H1.jointEval_mk, hzZero, H1.normalizedValue_mk hζ hu hzZero]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
    have hmZero : m = 0 := hbij.injective <| by
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, Pi.evalAddMonoidHom_apply,
        d0_apply, Prod.fst_sub, sub_self, smul_zero, sub_zero] using congrArg Prod.fst hm
    have hsub : (z : G → M) g - w = 0 := by
      simpa [hmZero, d0_apply] using (congrArg Prod.snd hm).symm
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    rfl

end Normalized

end TauCeti.ContCohomology
