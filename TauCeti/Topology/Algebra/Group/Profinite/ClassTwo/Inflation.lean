/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.GroupTheory.GroupExtension.Commutator
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.MaximalProP
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
public import TauCeti.Topology.Algebra.GroupExtension.Cohomology
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.Connected

/-!
# Inflation of continuous `H²` from abelian quotients

Let `G` be a profinite group, `ρ : G → A` a continuous homomorphism to a profinite abelian group,
and `M` a profinite abelian group with the trivial action. A class `c ∈ H²(A, M)` inflates to zero
on `G` exactly when `ρ` lifts continuously through a profinite extension of `A` by `M` of class
`c`. Such an extension has class at most two, and is pro-`ℓ` when `A` and `M` are. Hence the
inflation of `c` vanishes on `G` if and only if it vanishes on `G² = G ⧸ γ₂`, and, in the
pro-`ℓ` case, on `G²(ℓ)`. Cup products of continuous characters `G → ℤ/n` are the case
`A = ℤ/n × ℤ/n`.

The coefficients are written multiplicatively as a compact totally disconnected commutative group
`M`, which covers finite abelian groups and `ℤ_ℓ` at once.

## Main results

* `TauCeti.ProfiniteGroupExtension.exists_continuous_lift_iff_explicitMap2_eq_zero`: the lifting
  criterion.
* `TauCeti.trivialInflH2_eq_zero_iff_maximalNilpotentQuotient` and
  `TauCeti.trivialInflH2_eq_zero_iff_maximalProPQuotient_maximalNilpotentQuotient`: vanishing of
  inflation is detected on `G²`, respectively on `G²(ℓ)`.
* `TauCeti.characterCup_eq_zero_iff_maximalNilpotentQuotient` and
  `TauCeti.characterCup_eq_zero_iff_maximalProPQuotient_maximalNilpotentQuotient`: the corresponding
  statements for cup products of characters.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Section 1.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I §2.
-/

public section
namespace TauCeti
open ContCohomology Subgroup

universe u v w
/-! ### Continuous lifts and the class of a profinite extension -/
namespace ProfiniteGroupExtension
variable {A : Type u} {M : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [T2Space A] [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
  [MulDistribMulAction A M] [ContinuousSMul A M]
  {G : Type w} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [MulDistribMulAction G M] [ContinuousSMul G M]
  (X : ProfiniteGroupExtension A M)
/-- **A continuous homomorphism lifts through a profinite extension exactly when the inflation
of the class vanishes.** Here `X` is a profinite extension `1 → M → X.E → A → 1` with `A`
Hausdorff and `M` compact commutative, and `ρ : G → A` is continuous. The hypothesis `hsmul`
says that the action of `G` on `M` is the action of `A` restricted along `ρ`. -/
theorem exists_continuous_lift_iff_explicitMap2_eq_zero (ρ : G →ₜ* A)
    (hsmul : ∀ (g : G) (m : M), g • m = ρ g • m) :
    (∃ l : G →* X.E, Continuous l ∧ X.toGroupExtension.rightHom.comp l = ρ.toMonoidHom) ↔
      explicitMap2 A (Additive M) G (Additive M) ρ (AddMonoidHom.id _) continuous_id
        (ρ.id_additive_smul_of_smul_eq hsmul) X.contCohomologyClass = 0 := by
  let S := X.toGroupExtension
  let σ := X.continuousSection
  let α := GroupExtension.factorSet σ X.continuousSection_one X.inducesAction
  rw [contCohomologyClass_def,
    S.contCohomologyClass_eq X.continuous_inl X.continuous_rightHom X.inducesAction
      X.continuous_continuousSection X.continuousSection_one,
    ← FactorSet.contCohomologyClass_comap _ ρ hsmul, FactorSet.contCohomologyClass_eq_zero_iff]
  simp only [FactorSet.comap_apply]
  -- Multiplying two corrected values of the section collects the kernel factors.
  have hmul (x : G → M) (g h : G) :
      (S.inl (x g)⁻¹ * σ (ρ g)) * (S.inl (x h)⁻¹ * σ (ρ h)) =
        S.inl ((x g)⁻¹ * (g • (x h)⁻¹) * α (ρ g, ρ h)) * σ (ρ (g * h)) := by
    have h₁ : σ (ρ g) * S.inl (x h)⁻¹ = S.inl (g • (x h)⁻¹) * σ (ρ g) := by
      rw [hsmul, σ.inl_smul X.inducesAction, inv_mul_cancel_right]
    have h₂ : σ (ρ g) * σ (ρ h) = S.inl (α (ρ g, ρ h)) * σ (ρ (g * h)) := by
      dsimp only [α, S]
      rw [GroupExtension.inl_factorSet, ← map_mul ρ g h, inv_mul_cancel_right]
    simp only [map_mul]
    calc (S.inl (x g)⁻¹ * σ (ρ g)) * (S.inl (x h)⁻¹ * σ (ρ h))
        = S.inl (x g)⁻¹ * (σ (ρ g) * S.inl (x h)⁻¹) * σ (ρ h) := by simp only [mul_assoc]
      _ = S.inl (x g)⁻¹ * S.inl (g • (x h)⁻¹) * (σ (ρ g) * σ (ρ h)) := by
        rw [h₁]; simp only [mul_assoc]
      _ = _ := by rw [h₂, map_mul ρ g h]; simp only [mul_assoc]
  have hcomm (a b d e : M) : b / d * a = e ↔ d⁻¹ = a⁻¹ * b⁻¹ * e := by
    rw [div_eq_mul_inv]
    constructor
    · rintro rfl
      calc d⁻¹ = (a⁻¹ * a) * (b⁻¹ * b) * d⁻¹ := by simp
        _ = a⁻¹ * b⁻¹ * (b * d⁻¹ * a) := by ac_rfl
    · intro h
      rw [h]
      calc b * (a⁻¹ * b⁻¹ * e) * a = (a⁻¹ * a) * (b * b⁻¹) * e := by ac_rfl
        _ = e := by simp
  constructor
  · rintro ⟨l, hlc, hl⟩
    have hmem (g : G) : l g * (σ (ρ g))⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, σ.rightHom_section]
      exact mul_inv_eq_one.2 (DFunLike.congr_fun hl g)
    choose b hb using hmem
    have hbc : Continuous b := by
      have he : Topology.IsEmbedding ⇑S.inl :=
        (X.continuous_inl.isClosedEmbedding S.inl_injective).isEmbedding
      exact he.continuous_iff.2 <|
        (hlc.mul (X.continuous_continuousSection.comp ρ.continuous_toFun).inv).congr
          fun g => (hb g).symm
    refine ⟨fun g => (b g)⁻¹, hbc.inv, fun g h => ?_⟩
    have hlx (g : G) : S.inl ((b g)⁻¹)⁻¹ * σ (ρ g) = l g := by
      rw [inv_inv, hb, inv_mul_cancel_right]
    have he := hmul (fun g => (b g)⁻¹) g h
    rw [hlx, hlx, ← map_mul, ← hlx (g * h)] at he
    rw [hcomm, smul_inv']
    apply S.inl_injective
    have hcancel := congrArg (fun z => z * (σ (ρ (g * h)))⁻¹) he
    simpa only [mul_inv_cancel_right, inv_inv] using hcancel
  · rintro ⟨x, hxc, hx⟩
    let l : G →* X.E := MonoidHom.mk' (fun g => S.inl (x g)⁻¹ * σ (ρ g)) fun g h => by
      rw [hmul, (hcomm _ _ _ _).1 (hx g h), smul_inv']
      -- `α` is the factor set of the chosen section.
      rfl
    refine ⟨l, (X.continuous_inl.comp hxc.inv).mul
      (X.continuous_continuousSection.comp ρ.continuous_toFun), MonoidHom.ext fun g => ?_⟩
    -- The underlying function of `l` is the corrected section used to define it.
    change S.rightHom (S.inl (x g)⁻¹ * σ (ρ g)) = ρ g
    rw [map_mul, GroupExtension.rightHom_inl, one_mul, σ.rightHom_section]
end ProfiniteGroupExtension

attribute [local instance] trivialMulDistribMulAction
local instance {H : Type*} [Group H] [TopologicalSpace H]
    {B : Type*} [CommGroup B] [TopologicalSpace B] : ContinuousSMul H B := ⟨continuous_snd⟩
section TrivialInflation
variable {M : Type*} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
  {A H K : Type*} [Group A] [TopologicalSpace A] [ContinuousMul A]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [Group K] [TopologicalSpace K] [ContinuousMul K]

/-- Inflation of a class `c` of continuous `H²(H, M)` along the continuous homomorphism
`φ : K → H`, where both topological groups act trivially on the commutative group `M`. -/
noncomputable def trivialInflH2 (φ : K →ₜ* H) (c : H2 H (Additive M)) : H2 K (Additive M) :=
  explicitMap2 H (Additive M) K (Additive M) φ (AddMonoidHom.id _) continuous_id (fun _ _ => rfl) c

/-- Inflation with trivial coefficients is functorial in the source group. -/
theorem trivialInflH2_comp (φ : K →ₜ* H) (ψ : H →ₜ* A) (c : H2 A (Additive M)) :
    trivialInflH2 (ψ.comp φ) c = trivialInflH2 φ (trivialInflH2 ψ c) := by
  have h := DFunLike.congr_fun
    (explicitMap2_comp A (Additive M) H (Additive M) ψ (AddMonoidHom.id _) continuous_id
      (fun _ _ => rfl) K (Additive M) φ (AddMonoidHom.id _) continuous_id (fun _ _ => rfl)) c
  have hc := explicitMap2_congr_of_eq (G := A) (M := Additive M) (H := K) (N := Additive M)
    (ψ.comp φ) (ψ.comp φ) ((AddMonoidHom.id (Additive M)).comp (AddMonoidHom.id _))
    (AddMonoidHom.id _) (hf := continuous_id.comp continuous_id) (hq := continuous_id)
    (hφ := fun _ _ => rfl) (hψ := fun _ _ => rfl) rfl (AddMonoidHom.comp_id _)
  rw [hc] at h
  exact h
end TrivialInflation
section Inflation
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A] [T2Space A]
  {M : Type w} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M]

-- A common criterion for the two class-two quotients.
omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
private theorem trivialInflH2_eq_zero_iff_of_factor
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (π : G →ₜ* Q) (hπ : Function.Surjective π) (ρ : G →ₜ* A) (ρ' : Q →ₜ* A) (hρ : ρ'.comp π = ρ)
    (hf : ∀ (X : ProfiniteGroupExtension A M) (l : G →* X.E), Continuous l →
      ∃ l' : Q →* X.E, Continuous l' ∧ ∀ g, l' (π g) = l g)
    (c : H2 A (Additive M)) :
    trivialInflH2 ρ c = 0 ↔ trivialInflH2 ρ' c = 0 := by
  constructor
  · intro hG
    obtain ⟨X, rfl⟩ := ProfiniteGroupExtension.exists_contCohomologyClass_eq (G := A) (M := M) c
    obtain ⟨l, hlc, hl⟩ :=
      (X.exists_continuous_lift_iff_explicitMap2_eq_zero ρ (fun _ _ => rfl)).2 hG
    obtain ⟨l', hl'c, hl'⟩ := hf X l hlc
    refine (X.exists_continuous_lift_iff_explicitMap2_eq_zero ρ' (fun _ _ => rfl)).1
      ⟨l', hl'c, MonoidHom.ext fun y => ?_⟩
    obtain ⟨g, rfl⟩ := hπ y
    simp only [MonoidHom.comp_apply, hl']
    exact (DFunLike.congr_fun hl g).trans
      (DFunLike.congr_fun hρ g).symm
  · intro h
    rw [← hρ, trivialInflH2_comp, h]
    exact map_zero _
variable (ρ : G →ₜ* A) (c : H2 A (Additive M))
omit [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] [T2Space A]
  [IsTopologicalGroup M] [CompactSpace M] [TotallyDisconnectedSpace M] in
private theorem profiniteGroupExtension_class_two (X : ProfiniteGroupExtension A M) :
    (⊤ : Subgroup X.E).lowerCentralSeries 2 = ⊥ := haveI : IsMulCommutative A := ⟨⟨mul_comm⟩⟩
  X.toGroupExtension.lowerCentralSeries_two_eq_bot
    (X.inducesAction.range_inl_le_center_iff.2 (fun _ _ => rfl))

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- **Inflation from an abelian quotient vanishes on `G` if and only if it vanishes on `G²`.**
Here `G` is profinite, `ρ : G → A` is a continuous homomorphism to a profinite abelian group,
`M` is a profinite abelian group with trivial action, and `c ∈ H²(A, M)`. The right-hand side
uses the homomorphism `G² → A` induced by `ρ`. -/
theorem trivialInflH2_eq_zero_iff_maximalNilpotentQuotient :
    trivialInflH2 ρ c = 0 ↔
      trivialInflH2 (maximalNilpotentQuotient.liftContinuousOfComm ρ) c = 0 := by
  refine trivialInflH2_eq_zero_iff_of_factor
    ⟨maximalNilpotentQuotient.mk 2 G, maximalNilpotentQuotient.continuous_mk 2 G⟩
    (maximalNilpotentQuotient.mk_surjective 2 G) ρ _
    (ContinuousMonoidHom.ext fun g => maximalNilpotentQuotient.liftContinuousOfComm_mk ρ g) (fun X
    l hl => ?_) c
  have hX := profiniteGroupExtension_class_two X
  exact ⟨maximalNilpotentQuotient.lift hX l hl, maximalNilpotentQuotient.continuous_lift hX l hl,
    fun g => maximalNilpotentQuotient.lift_mk hX l hl g⟩

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- **When `A` and `M` are pro-`ℓ`, inflation vanishes on `G` if and only if it vanishes on
`G²(ℓ)`.** Here `G` is profinite, `ρ : G → A` is continuous with `A` profinite abelian,
`M` is profinite abelian with trivial action, and `c ∈ H²(A, M)`. The parameters `ℓ` and `hA`,
`hM` record the common pro-`ℓ` condition. -/
theorem trivialInflH2_eq_zero_iff_maximalProPQuotient_maximalNilpotentQuotient
    {ℓ : ℕ} (hA : IsProP ℓ A) (hM : IsProP ℓ M) :
    trivialInflH2 ρ c = 0 ↔ trivialInflH2 (maximalProPQuotient.liftMaximalNilpotentQuotient hA
        (CommGroup.lowerCentralSeries_two_eq_bot (Q := A)) ρ) c = 0 := by
  refine trivialInflH2_eq_zero_iff_of_factor
    ⟨(maximalProPQuotient.mk ℓ (maximalNilpotentQuotient 2 G)).comp
        (maximalNilpotentQuotient.mk 2 G), (maximalProPQuotient.continuous_mk ℓ _).comp
        (maximalNilpotentQuotient.continuous_mk 2 G)⟩
    ?_ ρ _ ?_ (fun X l hl => ?_) c
  · intro y
    obtain ⟨z, rfl⟩ := maximalProPQuotient.mk_surjective ℓ (maximalNilpotentQuotient 2 G) y
    obtain ⟨x, rfl⟩ := maximalNilpotentQuotient.mk_surjective 2 G z
    exact ⟨x, rfl⟩
  · exact ContinuousMonoidHom.ext fun g =>
      maximalProPQuotient.liftMaximalNilpotentQuotient_mk _ _ _ g
  · have hpro : IsProP ℓ X.E := X.toGroupExtension.isProP X.continuous_inl
        (X.toGroupExtension.rightHom.isOpenMap_of_sigmaCompact
          X.toGroupExtension.rightHom_surjective X.continuous_rightHom)
        hM hA
    exact (existsUnique_continuousMonoidHom_maximalProPQuotient_maximalNilpotentQuotient
      hpro (profiniteGroupExtension_class_two X) l hl).exists
end Inflation
/-! ### Cup products of continuous characters -/
section Cup
variable {n : ℕ}
local instance {K : Type*} [Group K] : DistribMulAction K (ZMod n) := trivialZModAction n K
local instance {K : Type*} [Group K] [TopologicalSpace K] : ContinuousSMul K (ZMod n) :=
  ⟨continuous_snd⟩
variable {K : Type*} [Group K] [TopologicalSpace K] [ContinuousMul K]
/-- The class in continuous `H¹(K, ℤ/n)` of a continuous character `χ : K → ℤ/n`, where `K`
acts trivially on `ℤ/n`. The character is written multiplicatively. -/
noncomputable def characterH1 (χ : K →ₜ* Multiplicative (ZMod n)) : H1 K (ZMod n) :=
  (H1EquivOfSmulEqSelf (fun _ _ => rfl)).symm (Additive.ofMul χ)

/-- The cup product `χ ∪ χ' ∈ H²(K, ℤ/n)` of two continuous characters
`χ, χ' : K → ℤ/n`, induced by multiplication of coefficients, with trivial action of `K`. -/
noncomputable def characterCup (χ χ' : K →ₜ* Multiplicative (ZMod n)) : H2 K (ZMod n) :=
  explicitCup11 K (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul continuous_mul
    (fun _ _ _ => rfl) (characterH1 χ) (characterH1 χ')
variable {H : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
omit [ContinuousMul K] [ContinuousMul H] in
/-- The cohomology class of a continuous character is natural in the source group. -/
theorem characterH1_comp (φ : H →ₜ* K) (χ : K →ₜ* Multiplicative (ZMod n)) :
    characterH1 (χ.comp φ) = explicitMap1 K (ZMod n) H (ZMod n) φ (AddMonoidHom.id _) continuous_id
        (fun _ _ => rfl) (characterH1 χ) := by
  apply (H1EquivOfSmulEqSelf (G := H) (M := ZMod n) (fun _ _ => rfl)).injective
  apply Additive.toMul.injective
  ext h
  rw [H1EquivOfSmulEqSelf_explicitMap1 (fun _ _ => rfl) (fun _ _ => rfl)]
  simp [characterH1]

/-- Cup products of continuous characters are natural in the source group. -/
theorem characterCup_comp (φ : H →ₜ* K) (χ χ' : K →ₜ* Multiplicative (ZMod n)) :
    characterCup (χ.comp φ) (χ'.comp φ) =
      explicitMap2 K (ZMod n) H (ZMod n) φ (AddMonoidHom.id _) continuous_id
        (fun _ _ => rfl) (characterCup χ χ') := by
  simp only [characterCup, characterH1_comp]
  exact (explicitMap2_explicitCup11 K (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul continuous_mul
    (fun _ _ _ => rfl) H (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul continuous_mul
    (fun _ _ _ => rfl) φ (AddMonoidHom.id _) (AddMonoidHom.id _) (AddMonoidHom.id _)
    continuous_id continuous_id continuous_id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (characterH1 χ) (characterH1 χ')).symm

/-- The cup product of two continuous characters is the inflation of the cup product of the
coordinate characters of `ℤ/n × ℤ/n` along the pair of characters. -/
theorem characterCup_eq_explicitMap2_prod (χ χ' : K →ₜ* Multiplicative (ZMod n)) :
    characterCup χ χ' =
      explicitMap2 (Multiplicative (ZMod n) × Multiplicative (ZMod n)) (ZMod n) K (ZMod n)
        (χ.prod χ') (AddMonoidHom.id _) continuous_id (fun _ _ => rfl)
        (characterCup (ContinuousMonoidHom.fst _ _) (ContinuousMonoidHom.snd _ _)) := by
  have hfst : (ContinuousMonoidHom.fst (Multiplicative (ZMod n))
      (Multiplicative (ZMod n))).comp (χ.prod χ') = χ := ContinuousMonoidHom.ext fun _ => rfl
  have hsnd : (ContinuousMonoidHom.snd (Multiplicative (ZMod n))
      (Multiplicative (ZMod n))).comp (χ.prod χ') = χ' := ContinuousMonoidHom.ext fun _ => rfl
  rw [← characterCup_comp, hfst, hsnd]

-- Transport coefficients along an additive equivalence continuous in both directions.
private noncomputable def characterCoeff {M : Type*} [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] (e : ZMod n ≃+ Additive M) (he : Continuous e)
    (he' : Continuous e.symm)
    {U : Type*} [Group U] [TopologicalSpace U] [ContinuousMul U] :
    H2 U (ZMod n) ≃+ H2 U (Additive M) :=
  explicitMap2Equiv U (ZMod n) U (Additive M) (ContinuousMulEquiv.refl U) e he he'
    (fun _ _ => rfl)

private theorem characterCoeff_eq_zero_iff {M : Type*} [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] (e : ZMod n ≃+ Additive M) (he : Continuous e)
    (he' : Continuous e.symm)
    (c : H2 K (ZMod n)) :
    characterCoeff e he he' c = 0 ↔ c = 0 :=
  (characterCoeff e he he').map_eq_zero_iff

private theorem characterCoeff_explicitMap2 {M : Type*} [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] (e : ZMod n ≃+ Additive M) (he : Continuous e)
    (he' : Continuous e.symm)
    (φ : H →ₜ* K) (c : H2 K (ZMod n)) :
    characterCoeff e he he' (explicitMap2 K (ZMod n) H (ZMod n) φ (AddMonoidHom.id _) continuous_id
      (fun _ _ => rfl) c) = trivialInflH2 φ (characterCoeff e he he' c) := by
  let f := e.toAddMonoidHom
  have h₁ := explicitMap2_comp K (ZMod n) H (ZMod n) φ (AddMonoidHom.id _) continuous_id
    (fun _ _ => rfl) H (Additive M)
    (ContinuousMonoidHom.id H) f he (fun _ _ => rfl)
  have h₂ := explicitMap2_comp K (ZMod n) K (Additive M)
    (ContinuousMonoidHom.id K) f he (fun _ _ => rfl)
    H (Additive M) φ (AddMonoidHom.id _) continuous_id (fun _ _ => rfl)
  have hc := explicitMap2_congr_of_eq (G := K) (M := ZMod n) (H := H)
    (N := Additive M)
    (φ.comp (ContinuousMonoidHom.id H)) ((ContinuousMonoidHom.id K).comp φ)
    (f.comp (AddMonoidHom.id _)) ((AddMonoidHom.id _).comp f)
    (hf := he.comp continuous_id) (hq := continuous_id.comp he)
    (hφ := fun _ _ => rfl) (hψ := fun _ _ => rfl)
    (ContinuousMonoidHom.ext fun _ => rfl) (AddMonoidHom.ext fun _ => rfl)
  have key := DFunLike.congr_fun (h₁.symm.trans (hc.trans h₂)) c
  -- Express the coefficient equivalence through its forward map.
  have hcoeff {U : Type*} [Group U] [TopologicalSpace U] [ContinuousMul U]
      (d : H2 U (ZMod n)) :
      characterCoeff e he he' d =
        explicitMap2 U (ZMod n) U (Additive M) (ContinuousMonoidHom.id U) f he
          (fun _ _ => rfl) d := by
    unfold characterCoeff
    rw [explicitMap2Equiv_apply]
    exact DFunLike.congr_fun
      (explicitMap2_congr_of_eq (G := U) (M := ZMod n) (H := U) (N := Additive M)
        (ContinuousMulEquiv.refl U).toContinuousMonoidHom (ContinuousMonoidHom.id U)
        e.toAddMonoidHom f (hf := he) (hq := he)
        (hφ := fun _ _ => rfl) (hψ := fun _ _ => rfl)
        (ContinuousMonoidHom.ext fun _ => rfl) rfl) d
  rw [hcoeff, hcoeff]
  exact key

private theorem characterCup_eq_zero_iff_trivialInflH2 (χ χ' : K →ₜ* Multiplicative (ZMod n)) :
    characterCup χ χ' = 0 ↔ trivialInflH2 (M := Multiplicative (ZMod n)) (χ.prod χ')
        (characterCoeff (M := Multiplicative (ZMod n))
          (AddEquiv.additiveMultiplicative (ZMod n)).symm continuous_id continuous_id
          (characterCup
            (K := Multiplicative (ZMod n) × Multiplicative (ZMod n))
            (ContinuousMonoidHom.fst _ _) (ContinuousMonoidHom.snd _ _))) = 0 := by
  have hz := characterCoeff_eq_zero_iff (M := Multiplicative (ZMod n))
    (AddEquiv.additiveMultiplicative (ZMod n)).symm continuous_id continuous_id (characterCup χ χ')
  rw [← hz, characterCup_eq_explicitMap2_prod,
    characterCoeff_explicitMap2 (M := Multiplicative (ZMod n))
      (AddEquiv.additiveMultiplicative (ZMod n)).symm continuous_id continuous_id]

variable [NeZero n] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
local instance : CompactSpace (Multiplicative (ZMod n)) := Finite.compactSpace
local instance : CompactSpace (Multiplicative (ZMod n) × Multiplicative (ZMod n)) :=
  Finite.compactSpace

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- **The cup product of two continuous characters vanishes on `G` if and only if it vanishes
on `G²`.** Here `G` is profinite and `χ, χ' : G → ℤ/n` are continuous characters, with `n ≠ 0`.
The right-hand side uses the characters of `G²` induced by `χ` and `χ'`. -/
theorem characterCup_eq_zero_iff_maximalNilpotentQuotient (χ χ' : G →ₜ* Multiplicative (ZMod n)) :
    characterCup χ χ' = 0 ↔ characterCup (maximalNilpotentQuotient.liftContinuousOfComm χ)
        (maximalNilpotentQuotient.liftContinuousOfComm χ') = 0 := by
  -- Compose the equivalences as terms to preserve the coefficient topology.
  refine (characterCup_eq_zero_iff_trivialInflH2 χ χ').trans
    ((trivialInflH2_eq_zero_iff_maximalNilpotentQuotient
      (M := Multiplicative (ZMod n)) (χ.prod χ') _).trans
      (Iff.trans ?_ (characterCup_eq_zero_iff_trivialInflH2
        (maximalNilpotentQuotient.liftContinuousOfComm χ)
        (maximalNilpotentQuotient.liftContinuousOfComm χ')).symm))
  congr! 2
  refine ContinuousMonoidHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := maximalNilpotentQuotient.mk_surjective 2 G y
  -- Evaluate the induced map on the pair and on each character.
  rw [maximalNilpotentQuotient.liftContinuousOfComm_mk (χ.prod χ')]
  apply Prod.ext
  · exact (maximalNilpotentQuotient.liftContinuousOfComm_mk χ x).symm
  · exact (maximalNilpotentQuotient.liftContinuousOfComm_mk χ' x).symm

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
/-- **For `n = ℓ ^ k`, the cup product of two continuous characters vanishes on `G` if and only
if it vanishes on `G²(ℓ)`.** Here `G` is profinite and `χ, χ' : G → ℤ/(ℓ ^ k)` are continuous
characters, with `ℓ ^ k ≠ 0`. -/
theorem characterCup_eq_zero_iff_maximalProPQuotient_maximalNilpotentQuotient
    {ℓ k : ℕ} [NeZero (ℓ ^ k)] (χ χ' : G →ₜ* Multiplicative (ZMod (ℓ ^ k))) :
    characterCup χ χ' = 0 ↔ characterCup
        (maximalProPQuotient.liftMaximalNilpotentQuotient (isProP_multiplicative_zmod_pow ℓ k)
          (CommGroup.lowerCentralSeries_two_eq_bot (Q := Multiplicative (ZMod (ℓ ^ k)))) χ)
        (maximalProPQuotient.liftMaximalNilpotentQuotient (isProP_multiplicative_zmod_pow ℓ k)
          (CommGroup.lowerCentralSeries_two_eq_bot (Q := Multiplicative (ZMod (ℓ ^ k)))) χ')
        = 0 := by
  have hz := isProP_multiplicative_zmod_pow ℓ k
  rw [characterCup_eq_zero_iff_trivialInflH2, characterCup_eq_zero_iff_trivialInflH2,
    trivialInflH2_eq_zero_iff_maximalProPQuotient_maximalNilpotentQuotient
      (χ.prod χ') _ (hz.prod hz) hz]
  congr! 2
  refine ContinuousMonoidHom.ext fun y => ?_
  obtain ⟨z, rfl⟩ := maximalProPQuotient.mk_surjective ℓ (maximalNilpotentQuotient 2 G) y
  obtain ⟨x, rfl⟩ := maximalNilpotentQuotient.mk_surjective 2 G z
  -- Evaluate the induced map on the pair and on each character.
  rw [maximalProPQuotient.liftMaximalNilpotentQuotient_mk _ _ (χ.prod χ') x]
  apply Prod.ext
  · exact (maximalProPQuotient.liftMaximalNilpotentQuotient_mk _ _ χ x).symm
  · exact (maximalProPQuotient.liftMaximalNilpotentQuotient_mk _ _ χ' x).symm

end Cup
end TauCeti
