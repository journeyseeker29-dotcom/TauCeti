/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Orbit
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight

/-!
# Holomorphic extensions of a weight to the open flag orbit

For an injective order `o`, a function on `U(diag ε)^Φ` is holomorphic of weight `u` precisely
when it has a holomorphic extension to the product of open flag orbits that transforms on the
right by the product of the diagonal characters of weight `u`. The extension is unique on
that product.

## Main definitions

* `IsOpenFlagOrbitExtension`: a holomorphic, right-equivariant extension on the open flag orbit.

## Main results

* `isHolOfWeight_iff_exists_openFlagOrbit_extension`: the extension characterization.
* `IsOpenFlagOrbitExtension.eqOn`: two extensions agreeing with the same function on the unitary
  group agree on the product of open flag orbits.

## References

* Tau Ceti Roadmap, `HolomorphicDiscreteSeriesOfUnitaryGroups` §9.8(a).
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n Φ : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]
  {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
  {F : (Φ → Fock.unitaryGroup ε) → ℂ}

/-- An extension of `F` to the product of open flag orbits, holomorphic there and equivariant on
the right under the product of triangular groups with character given by `u`. Analyticity is
stated in entrywise coordinates, as in `IsHolOfWeight`. -/
structure IsOpenFlagOrbitExtension (o : n → ℤ) (u : Φ → n → ℤ)
    (F : (Φ → Fock.unitaryGroup ε) → ℂ) (F' : (Φ → Matrix n n ℂ) → ℂ) : Prop where
  /-- The extension is analytic at each tuple in the orbit. -/
  analyticOnNhd : AnalyticOnNhd ℂ (F' ∘ fun w : Φ → n → n → ℂ ↦ fun τ ↦ Matrix.of (w τ))
    {w | ∀ τ, Matrix.of (w τ) ∈ openFlagOrbit ε o}
  /-- The extension restricts to the given function on the unitary group. -/
  restrict_eq :
    ∀ h : Φ → Fock.unitaryGroup ε, F' (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ)) = F h
  /-- Multiplication on the right by a tuple of triangular matrices acts through the weight. -/
  right_equivariant :
    ∀ (z : Φ → Matrix n n ℂ), (∀ τ, z τ ∈ openFlagOrbit ε o) →
      ∀ b : Φ → blockTriangularGroup ℂ o,
        F' (fun τ ↦ z τ * ((b τ : GL n ℂ) : Matrix n n ℂ)) =
          (∏ τ, diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) * F' z

/-- For an injective ordering, holomorphic functions of weight `u` are exactly the restrictions
of holomorphic extensions to the orbit that transform on the right by the character of `u`. -/
theorem isHolOfWeight_iff_exists_openFlagOrbit_extension (ho : o.Injective) :
    IsHolOfWeight ε o u F ↔ ∃ F', IsOpenFlagOrbitExtension o u F F' := by
  rw [isHolOfWeight_one_iff]
  constructor
  · rintro ⟨F', hF'⟩
    have hrestrict (h : Φ → Fock.unitaryGroup ε) :
        F' (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ)) = F h := by
      simpa [diagChar_one] using (hF' h 1).2
    refine ⟨F', ⟨?_, hrestrict, ?_⟩⟩
    · intro w hw
      obtain ⟨h, b, heq⟩ := exists_mul_eq_of_mem_openFlagOrbit_pi hw
      have hentry : w = fun τ i j ↦
          (((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) i j := by
        funext τ i j
        exact congrArg (fun z : Φ → Matrix n n ℂ ↦ z τ i j) heq
      rw [hentry]
      exact (hF' h b).1
    · intro z hz b
      obtain ⟨h, c, rfl⟩ := exists_mul_eq_of_mem_openFlagOrbit_pi hz
      have hchar :
          (∏ τ, diagChar (u τ) (((c τ * b τ : blockTriangularGroup ℂ o) : GL n ℂ) :
            Matrix n n ℂ)) =
          (∏ τ, diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) *
            (∏ τ, diagChar (u τ) ((c τ : GL n ℂ) : Matrix n n ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        change diagChar (u τ) (((c τ : GL n ℂ) : Matrix n n ℂ) *
          ((b τ : GL n ℂ) : Matrix n n ℂ)) = _
        rw [(mem_blockTriangularGroup_iff.mp (c τ).property).diagChar_mul
          (mem_blockTriangularGroup_iff.mp (b τ).property) ho, mul_comm]
      rw [(hF' h c).2, ← mul_assoc, ← hchar]
      simpa only [Pi.mul_apply, Subgroup.coe_mul, Units.val_mul, mul_assoc] using (hF' h (c * b)).2
  · rintro ⟨F', hF'⟩
    refine ⟨F', fun h b ↦ ⟨hF'.analyticOnNhd ?_, ?_⟩⟩
    · exact fun τ ↦ coe_mul_mem_openFlagOrbit (h τ).property (b τ).property
    · rw [hF'.right_equivariant _ (fun τ ↦ coe_mem_openFlagOrbit (h τ).property) b,
        hF'.restrict_eq h]

/-- Right equivariance determines an extension on the orbit from its unitary restriction. -/
theorem IsOpenFlagOrbitExtension.eqOn {F₁ F₂ : (Φ → Matrix n n ℂ) → ℂ}
    (h₁ : IsOpenFlagOrbitExtension o u F F₁) (h₂ : IsOpenFlagOrbitExtension o u F F₂) :
    Set.EqOn F₁ F₂ {z | ∀ τ, z τ ∈ openFlagOrbit ε o} := by
  intro z hz
  obtain ⟨h, b, rfl⟩ := exists_mul_eq_of_mem_openFlagOrbit_pi hz
  have hh (τ : Φ) : ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o :=
    coe_mem_openFlagOrbit (h τ).property
  rw [h₁.right_equivariant _ hh b, h₂.right_equivariant _ hh b, h₁.restrict_eq h, h₂.restrict_eq h]

end TauCeti.DiscreteSeries
