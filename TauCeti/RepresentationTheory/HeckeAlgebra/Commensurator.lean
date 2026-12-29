/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Supports of Hecke functions and the commensurator

A Hecke function for a subgroup `K` has finite support on the left cosets of `K`. If its
pullback by inversion is also a Hecke function, its support in the group lies in the
commensurator of `K`. Over a nontrivial commutative semiring these supports cover the
commensurator. This identifies the double cosets that can contribute to the Hecke algebra
when inversion preserves Hecke functions.
-/

public section

open DoubleCoset
open scoped Pointwise

namespace Subgroup

open Commensurable

variable {G : Type*} [Group G] {K : Subgroup G} {A : Type*} [CommSemiring A] {f : G → A}

/-- At a nonzero value of a Hecke function, the double coset contains finitely many left cosets. -/
theorem IsHeckeFunction.isFiniteRelIndex_of_ne_zero
    (hf : K.IsHeckeFunction f) {g : G} (hg : f g ≠ 0) :
    (ConjAct.toConjAct g • K).IsFiniteRelIndex K := by
  have hfin : (QuotientGroup.mk '' doubleCoset g K K : Set (G ⧸ K)).Finite := by
    refine hf.finite_support.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
    rw [Set.mem_ofPred_eq, QuotientGroup.apply_out_mk (f := f) (fun y _ hk ↦ hf.mul_right y hk),
      hf.mul_right _ hb, hf.mul_left _ ha]
    exact hg
  have hs := isCosetSystem_out_mul K K g
  have := hs.finite_iff.mpr hfin
  exact hs.isFiniteRelIndex

/-- If both a function and its pullback by inversion are Hecke functions for `K`, its support
lies in the commensurator of `K`. -/
theorem IsHeckeFunction.support_subset_commensurator
    (hf : K.IsHeckeFunction f) (hi : K.IsHeckeFunction (fun x ↦ f x⁻¹)) :
    Function.support f ⊆ (commensurator K : Set G) := by
  intro g hg
  rw [SetLike.mem_coe, commensurator_mem_iff, ← toConjAct_smul_eq_mulAut_conj_smul]
  have hne := Function.mem_support.mp hg
  refine ⟨hf.isFiniteRelIndex_of_ne_zero hne, ?_⟩
  have h := hi.isFiniteRelIndex_of_ne_zero (g := g⁻¹) (by simpa only [inv_inv] using hne)
  rw [isFiniteRelIndex_iff_relIndex_ne_zero] at h ⊢
  rwa [← relIndex_pointwise_smul (ConjAct.toConjAct g)⁻¹, inv_smul_smul,
    ← ConjAct.toConjAct_inv]

variable (K A) in
/-- Over a nontrivial commutative semiring, an element commensurates `K` exactly when some
Hecke function for `K` is nonzero there and its pullback by inversion is also Hecke. -/
theorem mem_commensurator_iff_exists_isHeckeFunction_and_comp_inv
    [Nontrivial A] (g : G) :
    g ∈ commensurator K ↔
      ∃ f : G → A, K.IsHeckeFunction f ∧ K.IsHeckeFunction (fun x ↦ f x⁻¹) ∧ f g ≠ 0 := by
  constructor
  · intro hg
    have hind (x : G) (hx : x ∈ commensurator K) :
        K.IsHeckeFunction ((doubleCoset x K K).indicator (1 : G → A)) := by
      rw [commensurator_mem_iff, ← toConjAct_smul_eq_mulAut_conj_smul] at hx
      have := hx.1
      exact K.isHeckeFunction_indicator_doubleCoset x
    refine ⟨_, hind g hg, ?_, ?_⟩
    · have he := indicator_doubleCoset_inv_map K K g (id : A → A) (by simp) (by simp)
      simp only [id_eq] at he
      rw [he]
      exact hind g⁻¹ ((commensurator K).inv_mem hg)
    · simp [mem_doubleCoset_self K K g]
  · rintro ⟨f, hf, hi, hg⟩
    exact hf.support_subset_commensurator hi (Function.mem_support.mpr hg)

end Subgroup
