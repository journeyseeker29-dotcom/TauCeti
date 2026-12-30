/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Frobenius polynomial relations on eigenquotients

A relation between Hecke operators and the powers of linear Frobenius on the source
representations specializes to an annihilating polynomial on an eigenquotient. The source
representations must be potentially `B_max`-admissible, and both the sources and the quotient
must admit a linear Frobenius at the same pair `(g, f)`.

## Main results

* `TauCeti.IsEigenQuotient.isKilledBy_of_isLinearFrob`: a weighted sum of Hecke operators
  composed with powers of linear Frobenius, vanishing on each source, gives a polynomial
  killing the quotient Frobenius with Hecke operators replaced by their eigenvalues.

## References

* Adapted from `New.Variety.IsEigenQuotient.isKilledBy` in `src/Lib/Shimura/Eigenspace.lean`
  of https://github.com/lsernau/grh-lean at `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Module Polynomial TensorProduct
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti

open GaloisRep Perfectoid

variable {p : ℕ} [Fact p.Prime] {Γ ι S κ : Type*} [Group Γ] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[p] (V i)] [∀ i, Module ℚ_[p] (V i)]
  [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (V i)]
  {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q] [Module ℚ_[p] Q] [Module (PadicAlgCl p) Q]
  [IsScalarTower ℤ_[p] ℚ_[p] Q] [IsScalarTower ℚ_[p] (PadicAlgCl p) Q]
  [IsScalarTower ℤ_[p] (PadicAlgCl p) Q]
  {ρ : ∀ i, Representation ℚ_[p] Γ (V i)} {r : Representation (PadicAlgCl p) Γ Q}
  {T : ∀ i, S → End ℚ_[p] (V i)} {θ : S → PadicAlgCl p} {F : ∀ i, V i →ₗ[ℚ_[p]] Q}
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {g : Γ} {f : ℕ}

private theorem span_smul_eigenQuotient (h : IsEigenQuotient ρ T θ r F) :
    Submodule.span ℤ_[p]
      (Set.range fun x : Σ t : PadicAlgCl p × ι, V t.2 ↦ x.1.1 • F x.1.2 x.2) = ⊤ := by
  have hspan := Submodule.span_smul_of_span_eq_top (R := ℤ_[p])
    (Submodule.span_univ (R := ℤ_[p]) (M := PadicAlgCl p))
    (Set.range fun x : Σ i, V i ↦ F x.1 x.2)
  rw [h.span_range_sigma_eq_top, Submodule.restrictScalars_top] at hspan
  refine eq_top_iff.2 (hspan ▸ Submodule.span_mono ?_)
  rintro _ ⟨c, -, _, ⟨⟨i, x⟩, rfl⟩, rfl⟩
  exact ⟨⟨(c, i), x⟩, rfl⟩

/-- Suppose `r` is an eigenquotient of potentially `B_max`-admissible representations `ρ i`
for the operators `T i s` and eigenvalues `θ s`. If `β i` and `βQ` are linear Frobenius operators
at `(g, f)` on the sources and quotient, respectively, and the weighted sum of `T i (t k)`
composed with `(β i) ^ d k` vanishes on each source, then the polynomial with terms
`C (m k * θ (t k)) * X ^ d k` kills the quotient Frobenius. -/
theorem IsEigenQuotient.isKilledBy_of_isLinearFrob (h : IsEigenQuotient ρ T θ r F)
    (hρ : ∀ i, IsPotentiallyMaxAdmissible j ((ρ i).restrictScalars ℤ_[p]))
    {β : ∀ i, End (BMax p) (BMax p ⊗[ℤ_[p]] V i)} {βQ : End (BMax p) (BMax p ⊗[ℤ_[p]] Q)}
    (hβ : ∀ i, IsLinearFrob j ((ρ i).restrictScalars ℤ_[p]) g f (β i))
    (hβQ : IsLinearFrob j (r.restrictScalars ℤ_[p]) g f βQ)
    {indices : Finset κ} {m : κ → ℤ} {t : κ → S} {d : κ → ℕ}
    (hrel : ∀ i, ∑ k ∈ indices,
      (m k • ((T i (t k)).restrictScalars ℤ_[p])).baseChange (BMax p) * β i ^ d k = 0) :
    IsKilledBy j (r.restrictScalars ℤ_[p]) g f
      (∑ k ∈ indices, C ((m k : PadicAlgCl p) * θ (t k)) * X ^ d k) := by
  let maps (c : PadicAlgCl p) (i : ι) : V i →ₗ[ℤ_[p]] Q := (c • F i).restrictScalars ℤ_[p]
  have hequiv (c : PadicAlgCl p) (i : ι) (s : Γ) (x : V i) :
      maps c i ((ρ i).restrictScalars ℤ_[p] s x) = r.restrictScalars ℤ_[p] s (maps c i x) := by
    simp only [maps, Representation.restrictScalars_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, h.map_apply, map_smul]
  have hspan := span_one_tmul_eq_top (A := BMax p) (span_smul_eigenQuotient h)
  refine hβQ.isKilledBy (isPotentiallyMaxAdmissible_iff_span_eq_top.2 ?_) ?_
  · rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨c, i⟩, x⟩, rfl⟩
    suffices (maps c i).baseChange (BMax p) (1 ⊗ₜ[ℤ_[p]] x) ∈
        Submodule.span (BMax p) (potentialPeriods j (r.restrictScalars ℤ_[p]) : Set _) by
      simpa only [LinearMap.baseChange_tmul, maps, LinearMap.restrictScalars_apply,
        LinearMap.smul_apply] using this
    apply Submodule.mapsTo_span (f := (maps c i).baseChange (BMax p))
      (fun _ hx ↦ baseChange_mem_potentialPeriods (Eventually.of_forall (hequiv c i)) hx)
    rw [isPotentiallyMaxAdmissible_iff_span_eq_top.1 (hρ i)]
    exact Submodule.mem_top
  · apply LinearMap.ext_on_range hspan
    rintro ⟨⟨c, i⟩, x⟩
    have hcoeff (k : κ) (y : BMax p ⊗[ℤ_[p]] V i) :
        baseChangeToModuleEnd ℤ_[p] (BMax p) (PadicAlgCl p) Q ((m k : PadicAlgCl p) * θ (t k))
            ((maps c i).baseChange (BMax p) y) =
          (maps c i).baseChange (BMax p)
            ((m k • ((T i (t k)).restrictScalars ℤ_[p])).baseChange (BMax p) y) := by
      have hm : DistribSMul.toLinearMap ℤ_[p] Q ((m k : PadicAlgCl p) * θ (t k)) ∘ₗ maps c i =
          maps c i ∘ₗ (m k • ((T i (t k)).restrictScalars ℤ_[p])) := by
        ext z
        simp only [maps, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
          LinearMap.restrictScalars_apply, LinearMap.smul_apply, map_zsmul, h.map_eigen,
          mul_smul, Int.cast_smul_eq_zsmul, smul_comm c (m k), smul_comm c (θ (t k))]
      simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply, baseChangeToModuleEnd_apply]
        using LinearMap.congr_fun (congrArg (LinearMap.baseChange (BMax p)) hm) y
    have hfrob (n : ℕ) (y : BMax p ⊗[ℤ_[p]] V i) :=
      ((hβ i).pow n).baseChange_apply (hβQ.pow n) (hρ i)
        (Eventually.of_forall (hequiv c i)) (hequiv c i (g ^ n)) y
    have htensor : (maps c i).baseChange (BMax p) (1 ⊗ₜ[ℤ_[p]] x) =
        (1 : BMax p) ⊗ₜ[ℤ_[p]] (c • F i x) := by
      simp only [LinearMap.baseChange_tmul, maps, LinearMap.restrictScalars_apply,
        LinearMap.smul_apply]
    have hrel_apply := LinearMap.congr_fun (hrel i) ((1 : BMax p) ⊗ₜ[ℤ_[p]] x)
    rw [LinearMap.zero_apply] at hrel_apply
    rw [← htensor, LinearMap.zero_apply,
      ← map_zero ((maps c i).baseChange (BMax p)), ← hrel_apply]
    simp only [eval₂_finsetSum, C_mul_X_pow_eq_monomial, eval₂_monomial, LinearMap.sum_apply,
      End.mul_apply, ← hfrob, hcoeff, map_sum]

end TauCeti
