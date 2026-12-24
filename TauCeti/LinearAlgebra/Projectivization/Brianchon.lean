/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Projectivization.Pascal
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints

/-!
# Brianchon's theorem
-/

public section

open Matrix QuadraticMap
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [Field K] {Q : QuadraticForm K (Fin 3 → K)}
  {L : (Fin 3 → K) →ₗ[K] Fin 3 → K}

/-- Let `L x` be the vector with `L x ⬝ᵥ w = polar Q x w` for all `w`. If `p` is the only point of
the line `t` at which `Q` vanishes and `L p ≠ 0`, then `L p` is a normal vector of `t`. -/
private theorem eq_mk_of_tangent (hL : ∀ x w, L x ⬝ᵥ w = polar Q x w) {t p : ℙ K (Fin 3 → K)}
    (ht : ∀ x, t.orthogonal x ∧ Q x.rep = 0 ↔ x = p) (hp : L p.rep ≠ 0) :
    t = mk K (L p.rep) hp := by
  obtain ⟨htp, hQ⟩ := (ht p).2 rfl
  induction t with | h n hn =>
  rw [← mk_rep p, orthogonal_mk] at htp
  rw [mk_eq_mk_iff_crossProduct_eq_zero, ← dotProduct_eq_zero_iff]
  intro z
  rw [dotProduct_comm, triple_product_permutation, triple_product_permutation, hL, polar_comm]
  refine polar_eq_zero_of_forall_mem_span_singleton
    (W := LinearMap.ker (dotProductEquiv K (Fin 3) n)) ?_ hQ (fun x hx hQx => ?_) ?_
  · simpa using htp
  · rcases eq_or_ne x 0 with rfl | hx₀
    · exact zero_mem _
    · rw [← mk_eq_mk_iff_mem_span hx₀ p.rep_ne_zero, mk_rep]
      exact (ht _).1 ⟨by simpa [orthogonal_mk] using hx, (map_rep_mk_eq_zero_iff hx₀).2 hQx⟩
  · simp [dot_cross_self]

/-- Let `L x` be the vector with `L x ⬝ᵥ w = polar Q x w` for all `w`. If the points `p i` are
distinct, `p 0, p 1, p 2` are not collinear, the lines `t i` are distinct and `p i` is the only
point of `t i` at which `Q` vanishes, then `L (p i) ≠ 0`. -/
private theorem map_rep_ne_zero_of_tangent (hL : ∀ x w, L x ⬝ᵥ w = polar Q x w)
    {p t : Fin 6 → ℙ K (Fin 3 → K)} (hp : p.Injective) (hcol : ¬ IsCollinear {p 0, p 1, p 2})
    (ht₀ : t.Injective) (ht : ∀ i x, (t i).orthogonal x ∧ Q x.rep = 0 ↔ x = p i) (i : Fin 6) :
    L (p i).rep ≠ 0 := by
  classical
  intro hi
  have hQp (j : Fin 6) : Q (p j).rep = 0 := ((ht j _).2 rfl).2
  -- If `L (p j) ≠ 0`, then `p i` lies on `t j`, so `p i = p j`.
  have hL₀ (j : Fin 6) : L (p j).rep = 0 := by
    by_contra hj
    refine hj ((ht j (p i)).1 ⟨?_, hQp i⟩ ▸ hi)
    rw [eq_mk_of_tangent hL (ht j) hj, ← mk_rep (p i), orthogonal_mk, hL, polar_comm, ← hL, hi,
      zero_dotProduct]
  have hli : LinearIndependent K ![(p 0).rep, (p 1).rep, (p 2).rep] :=
    (linearIndependent_iff_not_isCollinear_mk (rep_ne_zero _) (rep_ne_zero _) (rep_ne_zero _)).2
      (by simpa only [mk_rep] using hcol)
  -- So `Q` vanishes on the span of the `p j`, that is, everywhere.
  have hQ (v : Fin 3 → K) : Q v = 0 := by
    refine (isTotallyIsotropic_span_iff (s := Set.range ![(p 0).rep, (p 1).rep, (p 2).rep])).2
      ⟨?_, ?_⟩ v ?_
    · rintro _ ⟨j, rfl⟩
      fin_cases j <;> exact hQp _
    · rintro _ ⟨j, rfl⟩ w -
      rw [← hL]
      fin_cases j <;> simp [hL₀]
    · rw [hli.span_eq_top_of_card_eq_finrank (by simp)]
      exact Submodule.mem_top
  have h01 : t 0 ≠ t 1 := ht₀.ne (by decide)
  exact hp.ne (by decide : (0 : Fin 6) ≠ 1)
    (((ht 0 _).1 ⟨orthogonal_cross_left h01, hQ _⟩).symm.trans
      ((ht 1 _).1 ⟨orthogonal_cross_right h01, hQ _⟩))

/-- **Brianchon's theorem** -/
theorem brianchon [DecidableEq K] (Q : QuadraticForm K (Fin 3 → K))
    (p t : Fin 6 → ℙ K (Fin 3 → K))
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ IsCollinear {p i, p j, p k})
    (ht : ∀ i x, (t i).orthogonal x ∧ Q x.rep = 0 ↔ x = p i) :
    ∃ O, ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)),
      IsCollinear {cross (t i) (t (i + 1)), cross (t (i + 3)) (t (i + 4)), O} := by
  have hp₀ : p.Injective := fun i j h => by
    by_contra hij
    obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by decide +revert
    exact ne₁₂_of_not_isCollinear (hcol i j k hij hik hjk) h
  have ht₀ : t.Injective := fun i j h =>
    hp₀ ((ht j (p i)).1 ⟨h ▸ ((ht i _).2 rfl).1, ((ht i _).2 rfl).2⟩)
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → K) →ₗ[K] Fin 3 → K, ∀ x w, L x ⬝ᵥ w = polar Q x w :=
    ⟨(dotProductEquiv K (Fin 3)).symm.toLinearMap ∘ₗ Q.polarBilin, fun x w => by
      rw [← dotProductEquiv_apply_apply]
      simp⟩
  have hne := map_rep_ne_zero_of_tangent hL hp₀
    (hcol 0 1 2 (by decide) (by decide) (by decide)) ht₀ ht
  have htan (i : Fin 6) : t i = mk K (L (p i).rep) (hne i) := eq_mk_of_tangent hL (ht i) (hne i)
  by_cases hinj : Function.Injective L
  · -- The normals `L (p i)` of the tangents lie on the conic `Q ∘ L⁻¹`.
    let e := LinearEquiv.ofInjectiveEndo L hinj
    have he (v : Fin 3 → K) : e.symm (L v) = v := e.symm_apply_apply v
    have hnc {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        {S : Set (ℙ K (Fin 3 → K))} (hi : t i ∈ S) (hj : t j ∈ S) (hk : t k ∈ S) :
        ¬ IsCollinear S := by
      rw [isCollinear_iff_exists_orthogonal]
      rintro ⟨w, hw⟩
      have hl (l : Fin 6) (hl : t l ∈ S) : (p l).orthogonal
          (mk K (L w.rep) ((map_ne_zero_iff L hinj).2 w.rep_ne_zero)) := by
        have h := hw _ hl
        rw [htan l, ← mk_rep w, orthogonal_mk, hL] at h
        rw [← mk_rep (p l), orthogonal_mk, dotProduct_comm, hL, polar_comm, h]
      refine hcol i j k hij hik hjk (isCollinear_iff_exists_orthogonal.2 ⟨_, ?_⟩)
      simpa using ⟨hl i hi, hl j hj, hl k hk⟩
    obtain ⟨O, hO⟩ := isCollinear_iff_exists_orthogonal.1 <|
      (exists_quadraticForm_iff_isCollinear t (fun i => ht₀.ne (by decide +revert))
        (hnc (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
          (by simp) (by simp) (by simp))
        (hnc (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)
          (by simp) (by simp) (by simp))
        (hnc (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)
          (by simp) (by simp) (by simp))).1
        ⟨Q.comp e.symm.toLinearMap, fun h => hne 0 (dotProduct_eq_zero _ fun w => by
          have hQ (v : Fin 3 → K) : Q v = 0 := by simpa [he] using congr($h (L v))
          simp [hL, polar, hQ]), fun i => by
          rw [htan i, map_rep_mk_eq_zero_iff]
          simpa [he] using ((ht i _).2 rfl).2⟩
    have hdiag {a b : ℙ K (Fin 3 → K)} (h : (cross a b).orthogonal O) :
        IsCollinear {a, b, O} := by
      rcases eq_or_ne a b with rfl | hab
      · simp [isCollinear_pair]
      · exact (isCollinear_triple_iff_cross_orthogonal hab).2 h
    refine ⟨O, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨hdiag (hO _ (by simp)), hdiag (hO _ (by simp)), hdiag (hO _ (by simp))⟩
  · -- A kernel vector `v` of the polar form lies on every tangent, so all the meets are `[v]`.
    obtain ⟨v, hLv, hv⟩ : ∃ v, L v = 0 ∧ v ≠ 0 := by
      simpa [injective_iff_map_eq_zero] using hinj
    have hmem (i : Fin 6) : (mk K v hv).orthogonal (t i) := by
      rw [htan i, orthogonal_mk, dotProduct_comm, hL, polar_comm, ← hL, hLv, zero_dotProduct]
    refine ⟨mk K v hv, fun i _ => ?_⟩
    rw [← eq_cross_of_orthogonal (ht₀.ne (by decide +revert)) (hmem i) (hmem (i + 1)),
      ← eq_cross_of_orthogonal (ht₀.ne (by decide +revert)) (hmem (i + 3)) (hmem (i + 4))]
    simp

end Projectivization
