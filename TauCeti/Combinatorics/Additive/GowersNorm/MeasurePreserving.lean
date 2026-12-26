/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm

/-!
# Box norms under almost everywhere equality and measure-preserving maps

Let `X 0, …, X (k - 1)` carry σ-finite measures `μ i`, with product `P = Measure.pi μ`. The box
inner product of a family of functions on `∀ i, X i` depends only on their classes modulo
`P`-almost everywhere equality, and it is unchanged when every function is pulled back along
`x ↦ fun i ↦ T i (x i)` for measure-preserving maps `T i : X' i → X i`. The box norm inherits both
properties. The pullback statements assume that the functions are almost everywhere strongly
measurable; no integrability is needed.

## Main results

* `TauCeti.MeasureTheory.boxInner_congr_ae`, `TauCeti.MeasureTheory.boxNorm_congr_ae`: the box
  inner product and the box norm depend only on almost everywhere classes;
* `TauCeti.MeasureTheory.boxInner_comp_measurePreserving`,
  `TauCeti.MeasureTheory.boxNorm_comp_measurePreserving`: the box inner product and the box norm are
  invariant under pullback along a product of measure-preserving maps of the coordinates.

## References

* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open MeasureTheory Finset TauCeti.DiscreteCube

namespace TauCeti.MeasureTheory

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, SigmaFinite (μ i)]

/-! ### Almost everywhere equality -/

/-- The box inner product depends only on the almost everywhere classes of the functions of the
family. -/
theorem boxInner_congr_ae {F G : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (h : ∀ ω, F ω =ᵐ[Measure.pi μ] G ω) : boxInner μ F = boxInner μ G := by
  rw [boxInner_def, boxInner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun ω ↦
    (quasiMeasurePreserving_select μ ω).ae (h ω)] with x hx
  simp only [hx]

/-- The box norm depends only on the almost everywhere class of the function. -/
theorem boxNorm_congr_ae {F G : (∀ i, X i) → ℂ} (h : F =ᵐ[Measure.pi μ] G) :
    boxNorm μ F = boxNorm μ G := by
  rw [boxNorm_def, boxNorm_def, boxInner_congr_ae μ fun _ ↦ h]

/-! ### Changing the coordinates -/

variable {X' : Fin k → Type*} [∀ i, MeasurableSpace (X' i)] {μ' : ∀ i, Measure (X' i)}
  {T : ∀ i, X' i → X i}

/-- The box inner product is invariant under pulling back every function of the family along a
product of measure-preserving maps of the coordinates. -/
theorem boxInner_comp_measurePreserving (hT : ∀ i, MeasurePreserving (T i) (μ' i) (μ i))
    {F : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, AEStronglyMeasurable (F ω) (Measure.pi μ)) :
    boxInner μ' (fun ω x ↦ F ω fun i ↦ T i (x i)) = boxInner μ F := by
  have (i : Fin k) : SigmaFinite (μ' i) :=
    .of_map _ (hT i).aemeasurable ((hT i).map_eq ▸ inferInstance)
  have hpi := measurePreserving_pi μ' μ hT
  have hprod := hpi.prod hpi
  have hsel (ω : Fin k → Bool) (x₀ x₁ : ∀ i, X' i) :
      (fun i ↦ T i (select ω x₀ x₁ i)) = select ω (fun i ↦ T i (x₀ i)) fun i ↦ T i (x₁ i) := by
    ext i
    simp only [select_apply, apply_ite (T i)]
  have hmeas : AEStronglyMeasurable (fun x : (∀ i, X i) × (∀ i, X i) ↦
      ∏ ω, conjPow ω (F ω (select ω x.1 x.2))) ((Measure.pi μ).prod (Measure.pi μ)) :=
    Finset.aestronglyMeasurable_fun_prod _ fun ω _ ↦
      (continuous_conjPow ω).comp_aestronglyMeasurable
        ((hF ω).comp_quasiMeasurePreserving (quasiMeasurePreserving_select μ ω))
  simp only [boxInner_def, hsel]
  rw [← hprod.map_eq] at hmeas ⊢
  exact (integral_map hprod.aemeasurable hmeas).symm

/-- **Invariance of the box norm under measure-preserving maps of the coordinates.** -/
theorem boxNorm_comp_measurePreserving (hT : ∀ i, MeasurePreserving (T i) (μ' i) (μ i))
    {F : (∀ i, X i) → ℂ} (hF : AEStronglyMeasurable F (Measure.pi μ)) :
    boxNorm μ' (fun x ↦ F fun i ↦ T i (x i)) = boxNorm μ F := by
  rw [boxNorm_def, boxNorm_def, boxInner_comp_measurePreserving μ hT fun _ ↦ hF]

end TauCeti.MeasureTheory
