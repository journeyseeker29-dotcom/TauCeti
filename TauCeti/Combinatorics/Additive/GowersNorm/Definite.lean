/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm
import TauCeti.Combinatorics.Additive.GowersNorm.MeasurePreserving
import TauCeti.Combinatorics.Additive.GowersNorm.Seminorm
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Box norms of dimension at least two are definite

Let `X 0, …, X (k - 1)` carry probability measures `μ i`, with product `P = Measure.pi μ`, and let
`F : (∀ i, X i) → ℂ` lie in `L^(2 ^ k)(P)`. By
`TauCeti.MeasureTheory.norm_integral_mul_prod_le_boxNorm`, the box norm of `F` bounds the integral
of `F` against every product `∏ j, u j` of `1`-bounded functions such that `u j` ignores the
coordinate `j`.

For `k ≥ 2` the indicator of a measurable box `∏ i, s i` is such a product, so the box norm bounds
every integral `∫ x in ∏ i, s i, F x`. As the boxes generate the product σ-algebra, the box norm of
`F` vanishes only if `F` vanishes almost everywhere. In dimension one this fails, since there the
box norm of `F` is `‖∫ F dP‖` (`TauCeti.MeasureTheory.boxNorm_eq_norm_integral`).

## Main results

* `TauCeti.MeasureTheory.norm_integral_le_boxNorm`: `‖∫ F dP‖ ≤ boxNorm μ F`;
* `TauCeti.MeasureTheory.norm_setIntegral_pi_le_boxNorm`: for `k ≥ 2`, the integral of `F` over a
  measurable box is at most `boxNorm μ F` in norm;
* `TauCeti.MeasureTheory.boxNorm_eq_zero_iff`: **definiteness**, for `k ≥ 2`: the box norm of `F`
  vanishes if and only if `F` vanishes almost everywhere.

## References

* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open MeasureTheory Finset

namespace TauCeti.MeasureTheory

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- In positive dimension, the norm of the integral of a function in `L^(2 ^ k)` is at most its box
norm. In dimension one the two are equal (`TauCeti.MeasureTheory.boxNorm_eq_norm_integral`). -/
theorem norm_integral_le_boxNorm (hk : k ≠ 0) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) : ‖∫ x, F x ∂Measure.pi μ‖ ≤ boxNorm μ F := by
  simpa using norm_integral_mul_prod_le_boxNorm μ hk hF (u := fun _ _ ↦ 1)
    (fun _ ↦ aestronglyMeasurable_const) (by simp) fun _ _ _ _ ↦ rfl

/-- **Integrals over boxes.** In dimension at least two, the norm of the integral of a function in
`L^(2 ^ k)` over a measurable box is at most its box norm. In dimension one this fails: a function
of integral zero has box norm zero. -/
theorem norm_setIntegral_pi_le_boxNorm (hk : 2 ≤ k) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) {s : ∀ i, Set (X i)} (hs : ∀ i, MeasurableSet (s i)) :
    ‖∫ x in Set.univ.pi s, F x ∂Measure.pi μ‖ ≤ boxNorm μ F := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have hmeas (j : Fin k) : MeasurableSet (({j}ᶜ : Set (Fin k)).pi s) :=
    .pi (Set.to_countable _) fun i _ ↦ hs i
  -- Every coordinate is constrained by the box that leaves out some other coordinate `j`.
  have hinter : ⋂ j ∈ (univ : Finset (Fin k)), ({j}ᶜ : Set (Fin k)).pi s = Set.univ.pi s := by
    ext x
    simp only [mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_pi, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_univ, true_implies]
    refine ⟨fun h i ↦ ?_, fun h _ i _ ↦ h i⟩
    obtain ⟨j, hj⟩ := exists_ne i
    exact h j i hj.symm
  have hprod (x : ∀ i, X i) : (Set.univ.pi s).indicator F x =
      F x * ∏ j, (({j}ᶜ : Set (Fin k)).pi s).indicator (fun _ ↦ 1) x := by
    rw [prod_indicator_const_apply, hinter]
    by_cases hx : x ∈ Set.univ.pi s <;> simp [hx]
  rw [← integral_indicator (.univ_pi hs), integral_congr_ae (ae_of_all _ hprod)]
  refine norm_integral_mul_prod_le_boxNorm μ (by lia) hF
    (fun j ↦ aestronglyMeasurable_const.indicator (hmeas j))
    (fun j x ↦ (norm_indicator_le_norm_self _ x).trans (by simp)) ?_
  exact fun j x y hxy ↦ Set.indicator_const_eq_indicator_const <|
    forall₂_congr fun i hi ↦ by rw [hxy i (Set.mem_compl_singleton_iff.1 hi)]

/-- **Box norms of dimension at least two are definite**: the box norm of a function in
`L^(2 ^ k)` vanishes if and only if the function vanishes almost everywhere. -/
theorem boxNorm_eq_zero_iff (hk : 2 ≤ k) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) : boxNorm μ F = 0 ↔ F =ᵐ[Measure.pi μ] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [boxNorm_congr_ae μ h, boxNorm_zero]⟩
  have hint : Integrable F (Measure.pi μ) := hF.integrable (one_le_pow₀ one_le_two)
  refine ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
    (fun _ : Unit ↦ Set.univ) (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ _ ↦ .univ, Set.pi_univ _⟩)
    (Set.iUnion_const _) (fun _ ↦ hint.integrableOn) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact norm_le_zero_iff.1 <|
    h ▸ norm_setIntegral_pi_le_boxNorm μ hk hF fun i ↦ hs i (Set.mem_univ i)

end TauCeti.MeasureTheory
