/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.Normed.Operator.Compact.Nonlinear
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Schauder's fixed-point theorem

**The Schauder–Tychonoff fixed-point theorem**: let `C` be a nonempty convex subset of a Hausdorff
locally convex real topological vector space, let `K ⊆ C` be compact, and let `f` be continuous on
`C` with `f '' C ⊆ K`. Then `f` has a fixed point in `C` (`TauCeti.schauder_tychonoff`). The set
`C` need not be closed; for `K = C` this is the theorem for compact convex sets.

**Schauder's fixed-point theorem** is the case of a nonempty closed convex subset `C` of a real
normed space and a continuous self-map `f` of `C` whose image `f '' C` has compact closure
(`TauCeti.schauderFixedPoint_closedConvex_continuousOn`). Neither boundedness of `C` nor
completeness of the space is needed: the closure of the image does the work of both. In particular
every continuous self-map of a nonempty compact convex set has a fixed point
(`TauCeti.schauderFixedPoint_compactConvex`), whatever the dimension of the ambient space.

The proof is Schauder's. Let `V` be a convex neighbourhood of `0`. Finitely many translates
`x i + interior V` with `x i ∈ C` cover `K`, and a partition of unity `ρ` on `K` subordinate to
this cover gives a continuous map `P` from `K` to the simplex spanned by the unit vectors of
`ι → ℝ`. If `L` is the linear map sending the `i`-th unit vector to `x i`, then `L` maps the simplex
into `C`, and Brouwer's theorem (`TauCeti.brouwerFixedPoint_compactConvex`) gives a fixed point
`w` of `P ∘ f ∘ L`. The point `x = L w` satisfies `f x - x ∈ V`, because `f x - x` is the convex
combination of the vectors `f x - x i` with weights `ρ i (f x)`
(`TauCeti.exists_sub_mem_of_isCompact`). Brouwer's theorem is applied in `ι → ℝ`, so the
topology of the ambient space need not come from a norm. If the convex neighbourhoods of `0` form
a basis, compactness of `K` gives a limit of such approximate fixed points, and this limit is a
fixed point.

The **Leray–Schauder** form replaces the invariance of a set by a condition on the boundary of a
ball: if `T` is continuous on the closed ball of radius `R > 0` with relatively compact image,
and no `u` with `‖u‖ = R` solves `u = θ • T u` for `0 < θ < 1`, then `T` has a fixed point in
the ball (`TauCeti.leraySchauderFixedPoint_closedBall`). The proof applies Schauder's theorem to
`T` followed by the radial retraction onto the ball. **Schaefer's theorem** is the a priori
estimate form used for nonlinear elliptic equations: a continuous map sending bounded sets to
relatively compact sets, whose solutions of `u = θ • T u`, `0 < θ < 1`, form a bounded set, has
a fixed point (`TauCeti.schaeferFixedPoint`). When the whole range of `T` is relatively compact,
the solutions of `u = θ • T u` with `θ` in a compact set of parameters form a compact set
(`TauCeti.isCompact_setOf_eq_smul`).

## Main results

* `TauCeti.exists_sub_mem_of_isCompact`: approximate fixed points in a topological vector space.
* `TauCeti.schauder_tychonoff`: the Schauder–Tychonoff theorem in a Hausdorff locally convex space.
* `TauCeti.exists_dist_le_of_isCompact_closure_image`: approximate fixed points in a normed space.
* `TauCeti.schauderFixedPoint_closedConvex_continuousOn`: Schauder's theorem for a function of
  the ambient space.
* `TauCeti.schauderFixedPoint_closedConvex`: Schauder's theorem for a bundled self-map.
* `TauCeti.schauderFixedPoint_compactConvex`: Schauder's theorem for compact convex sets.
* `TauCeti.exists_sum_smul_apply_apply_eq_self`: if `g` maps a closed convex set `C` into a
  compact set covered by the preimages of the interior of `C` under finitely many maps `f i`,
  then some `x ∈ C` is a convex combination of the points `f i (g x)`.
* `TauCeti.leraySchauderFixedPoint_closedBall`: the Leray–Schauder boundary condition on a ball.
* `TauCeti.schaeferFixedPoint`: Schaefer's a priori bound form.
* `TauCeti.isCompact_setOf_eq_smul`: compactness of the solutions of `u = θ • T u` over a compact
  set of parameters `θ`, for `T` with relatively compact range.

## References

* J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
* A. Tychonoff, *Ein Fixpunktsatz*, Math. Ann. 111 (1935), 767–776.
* S. A. Morris and E. S. Noussair, *The Schauder–Tychonoff fixed point theorem and applications*,
  Matematický časopis 25 (1975), 165–172, Theorem 2.6.
* H. Schaefer, *Über die Methode der a priori-Schranken*, Math. Ann. 129 (1955), 415–416.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 11.1 and 11.3 and Corollary 11.2.
-/

public section

open Filter Function Metric Set Topology

namespace TauCeti

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {C K : Set E}

/-- **Approximate fixed points in a topological vector space**: let `C` be a nonempty convex subset
of a real topological vector space, `K` a compact subset of the closure of `C`, and `f` a function
continuous on `C` and mapping `C` into `K`. Then for every convex neighbourhood `V` of `0` some
`x ∈ C` satisfies `f x - x ∈ V`. -/
theorem exists_sub_mem_of_isCompact (hC : Convex ℝ C) (hne : C.Nonempty) (hK : IsCompact K)
    (hKC : K ⊆ closure C) {f : E → E} (hf : ContinuousOn f C) (hfK : MapsTo f C K) {V : Set E}
    (hV : Convex ℝ V) (hV₀ : V ∈ 𝓝 0) : ∃ x ∈ C, f x - x ∈ V := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- Finitely many translates `i + interior V` with `i ∈ C` cover `K`; `ρ` is subordinate to them.
  have hU (c : E) : IsOpen ((fun y : K ↦ (y : E) - c) ⁻¹' interior V) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : C ↦ (fun y : K ↦ (y : E) - c) ⁻¹' interior V) (fun c ↦ hU c) fun y _ ↦ by
      obtain ⟨c, hcV, hcC⟩ := mem_closure_iff.1 (hKC y.property)
        ((fun c ↦ (y : E) - c) ⁻¹' interior V) (isOpen_interior.preimage (by fun_prop))
        (by simpa using mem_interior_iff_mem_nhds.2 hV₀)
      exact mem_iUnion.2 ⟨⟨c, hcC⟩, hcV⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t ↦ (fun y : K ↦ (y : E) - (i : C)) ⁻¹' interior V) (fun i ↦ hU (i : C))
    (by simpa only [iUnion_subtype] using ht)
  -- `D` is the simplex of `t → ℝ`, `P : K → D` has the coordinates `ρ i`, and `L` maps `D` to `C`.
  let D : Set (t → ℝ) := convexHull ℝ (range fun i ↦ Pi.single i 1)
  let P : K → t → ℝ := fun y ↦ ∑ᶠ i, ρ i y • Pi.single i 1
  let L : (t → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun i : t ↦ ((i : C) : E)
  have hP (y : K) : P y ∈ D := ρ.finsum_smul_mem_convex (g := fun i _ ↦ Pi.single i 1)
    (mem_univ y) (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)) (convex_convexHull ℝ _)
  have hPc : Continuous P := ρ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const
  have hL : MapsTo L D C := convexHull_min
    (range_subset_iff.2 fun i ↦ by simp [L]) (hC.linear_preimage L)
  have hLP (y : K) : L (P y) = ∑ i, ρ i y • ((i : C) : E) := by
    simp [P, L, finsum_eq_sum_of_fintype]
  -- Brouwer's theorem on `D` gives a fixed point `w` of `P ∘ f ∘ L`.
  obtain ⟨c, hc⟩ := hne
  obtain ⟨w, hw⟩ := brouwerFixedPoint_compactConvex (C := D)
    ((finite_range _).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) ⟨_, hP ⟨f c, hfK hc⟩⟩
    ⟨fun w ↦ ⟨P ((hfK.comp hL).restrict (f ∘ L) D K w), hP _⟩,
      (hPc.comp ((hf.comp L.continuous_on_pi.continuousOn hL).mapsToRestrict _)).subtype_mk _⟩
  have hx : L w ∈ C := hL w.property
  refine ⟨L w, hx, ?_⟩
  let y : K := ⟨f (L w), hfK hx⟩
  have hwy : L w = ∑ i, ρ i y • ((i : C) : E) := by
    rw [← hLP y]
    exact congrArg L (congrArg Subtype.val hw).symm
  have hsum : ∑ i, ρ i y = 1 := by rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ y)]
  have hyV := ρ.finsum_smul_mem_convex (g := fun i y ↦ (y : E) - (i : C)) (mem_univ y)
    (fun i hi ↦ interior_subset (hρ i (subset_tsupport _ hi))) hV
  simpa only [finsum_eq_sum_of_fintype, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
    one_smul, ← hwy] using hyV

/-- **The Schauder–Tychonoff fixed-point theorem**: let `C` be a nonempty convex subset of a
Hausdorff locally convex real topological vector space, and let `K ⊆ C` be compact. Then every
function `f` that is continuous on `C` and maps `C` into `K` has a fixed point in `C`. -/
theorem schauder_tychonoff [LocallyConvexSpace ℝ E] [T2Space E] (hC : Convex ℝ C)
    (hne : C.Nonempty) (hK : IsCompact K) (hKC : K ⊆ C) {f : E → E} (hf : ContinuousOn f C)
    (hfK : MapsTo f C K) : ∃ x ∈ C, IsFixedPt f x := by
  -- By approximate fixed points, some ultrafilter `u` on `C` satisfies `f x - x → 0`.
  have : NeBot (comap (fun x ↦ f x - x) (𝓝 0) ⊓ 𝓟 C) := inf_principal_neBot_iff.2 fun U hU ↦ by
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
    obtain ⟨V, ⟨hV₀, hV⟩, hVW⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.1 hW
    obtain ⟨x, hx, hxV⟩ :=
      exists_sub_mem_of_isCompact hC hne hK (hKC.trans subset_closure) hf hfK hV hV₀
    exact ⟨x, hWU (hVW hxV), hx⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (comap (fun x ↦ f x - x) (𝓝 0) ⊓ 𝓟 C)
  obtain ⟨hu₀, huC⟩ := le_inf_iff.1 hu
  -- By compactness of `K`, `f` converges along `u` to some `z ∈ K`; hence so does the identity.
  obtain ⟨z, hz, hfz⟩ := hK.ultrafilter_le_nhds' (u.map f) (mem_of_superset (le_principal_iff.1 huC) hfK)
  replace hfz : Tendsto f u (𝓝 z) := hfz
  have huz : Tendsto id u (𝓝 z) := by
    simpa [Function.id_def] using hfz.sub (tendsto_iff_comap.2 hu₀)
  exact ⟨z, hKC hz, tendsto_nhds_unique
    ((hf z (hKC hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨huz, le_principal_iff.1 huC⟩)) hfz⟩

end TopologicalVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- **Approximate fixed points**: a continuous self-map `f` of a nonempty closed convex set `C`
in a real normed space, whose image has compact closure, moves some point of `C` by at most `ε`,
for every `ε > 0`. -/
theorem exists_dist_le_of_isCompact_closure_image (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hfC : MapsTo f C C)
    (hK : IsCompact (closure (f '' C))) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, dist (f x) x ≤ ε := by
  obtain ⟨x, hx, hfx⟩ := exists_sub_mem_of_isCompact hconv hne hK
    (closure_mono (image_subset_iff.2 hfC)) hf (fun x hx ↦ subset_closure (mem_image_of_mem f hx))
    (convex_closedBall 0 ε) (closedBall_mem_nhds 0 hε)
  exact ⟨x, hx, by simpa [dist_eq_norm] using hfx⟩

/-- **Schauder's fixed-point theorem**: a continuous self-map `f` of a nonempty closed convex set
`C` in a real normed space, whose image has compact closure, has a fixed point. -/
theorem schauderFixedPoint_closedConvex_continuousOn (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hfC : MapsTo f C C)
    (hK : IsCompact (closure (f '' C))) : ∃ x ∈ C, IsFixedPt f x :=
  schauder_tychonoff hconv hne hK (closure_minimal (image_subset_iff.2 hfC) hC) hf fun _ hx ↦
    subset_closure (mem_image_of_mem f hx)

/-- **Schauder's fixed-point theorem**: a continuous self-map of a nonempty closed convex set `C`
in a real normed space, whose range has compact closure in the space, has a fixed point. -/
theorem schauderFixedPoint_closedConvex (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (f : C(C, C)) (hK : IsCompact (closure (range fun x ↦ (f x : E)))) :
    ∃ x, IsFixedPt f x := by
  classical
  -- Extend `f` to the ambient space by the identity off `C`.
  let g : E → E := fun x ↦ if hx : x ∈ C then f ⟨x, hx⟩ else x
  have hg : ∀ x : C, g x = f x := fun x ↦ by simp [g]
  have hgC : MapsTo g C C := fun x hx ↦ (hg ⟨x, hx⟩).symm ▸ (f ⟨x, hx⟩).property
  have hgc : ContinuousOn g C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp f.continuous).congr fun x ↦ (hg x).symm
  have himage : g '' C = range fun x ↦ (f x : E) := by
    rw [image_eq_range]
    exact congrArg range (funext hg)
  obtain ⟨x, hx, hfx⟩ :=
    schauderFixedPoint_closedConvex_continuousOn hC hconv hne hgc hgC (himage ▸ hK)
  exact ⟨⟨x, hx⟩, Subtype.ext ((hg ⟨x, hx⟩).symm.trans hfx)⟩

/-- **Schauder's fixed-point theorem for compact convex sets**: every continuous self-map of a
nonempty compact convex subset of a real normed space has a fixed point. Unlike
`TauCeti.brouwerFixedPoint_compactConvex_finiteSpan`, the set need not lie in a
finite-dimensional subspace. -/
theorem schauderFixedPoint_compactConvex (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (f : C(C, C)) : ∃ x, IsFixedPt f x :=
  schauderFixedPoint_closedConvex hC.isClosed hconv hne f <| hC.of_isClosed_subset
    isClosed_closure (closure_minimal (range_subset_iff.2 fun x ↦ (f x).property) hC.isClosed)

/-- **Convex-combination fixed points**: let `g` map a nonempty closed convex set `C`
continuously into a compact set `S`, and let `f i` be finitely many continuous maps such that each
point of `S` is sent into the interior of `C` by some `f i`. Then some `x ∈ C` is a convex
combination of the points `f i (g x)`. This is the fixed-point step of Lomonosov's lemma. -/
theorem exists_sum_smul_apply_apply_eq_self {ι : Type*} [Fintype ι] (hC : IsClosed C)
    (hconv : Convex ℝ C) (hne : C.Nonempty) {f : ι → E → E} (hf : ∀ i, Continuous (f i))
    {g : E → E} (hg : ContinuousOn g C) {S : Set E} (hS : IsCompact S) (hgS : MapsTo g C S)
    (hcover : S ⊆ ⋃ i, f i ⁻¹' interior C) :
    ∃ x ∈ C, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • f i (g x) = x := by
  -- A partition of unity `w` on `S` subordinate to the cover averages the `f i` into a
  -- continuous self-map `Ψ` of `C`.
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate hS.isClosed
    (fun i ↦ f i ⁻¹' interior C) (fun i ↦ isOpen_interior.preimage (hf i)) hcover
  set Ψ : E → E := fun x ↦ ∑ᶠ i, w i (g x) • f i (g x)
  have hΨc : ContinuousOn Ψ C :=
    (w.continuous_finsum_smul fun i _ _ ↦ (hf i).continuousAt).comp_continuousOn hg
  have hΨC : MapsTo Ψ C C := fun x hx ↦
    w.finsum_smul_mem_convex (hgS hx) (fun i hi ↦ interior_subset (hw i (subset_tsupport _ hi)))
      hconv
  -- The image of `Ψ` lies in the compact image of `[0, 1]^ι × S` under `F`.
  set F : (ι → ℝ) × E → E := fun p ↦ ∑ i, p.1 i • f i p.2
  have hΨK : IsCompact (closure (Ψ '' C)) := by
    have hcpt : IsCompact (F '' (univ.pi (fun _ : ι ↦ Icc (0 : ℝ) 1) ×ˢ S)) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod hS).image (by fun_prop)
    refine hcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcpt.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(fun i ↦ w i (g x), g x), ⟨fun i _ ↦ ⟨w.nonneg i _, w.le_one i _⟩, hgS hx⟩,
      (finsum_eq_sum_of_fintype _).symm⟩
  obtain ⟨x, hxC, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn hC hconv hne hΨc hΨC hΨK
  refine ⟨x, hxC, fun i ↦ w i (g x), fun i ↦ w.nonneg i _, ?_, ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact w.sum_eq_one (hgS hxC)
  · rw [← finsum_eq_sum_of_fintype]
    exact hfix

/-- **The Leray–Schauder fixed-point theorem** on a ball: let `T` be continuous on the closed
ball of radius `R > 0` about the origin, with image of compact closure. If no `u` with
`‖u‖ = R` solves `u = θ • T u` for `0 < θ < 1`, then `T` has a fixed point in the ball. -/
theorem leraySchauderFixedPoint_closedBall {R : ℝ} (hR : 0 < R) {T : E → E}
    (hT : ContinuousOn T (closedBall 0 R)) (hK : IsCompact (closure (T '' closedBall 0 R)))
    (hbd : ∀ u, ‖u‖ = R → ∀ θ ∈ Ioo (0 : ℝ) 1, u ≠ θ • T u) :
    ∃ u ∈ closedBall 0 R, IsFixedPt T u := by
  -- Apply Schauder's theorem to `T` followed by the radial retraction onto the ball.
  have hr : Continuous (radialRetraction (E := E) R) :=
    (lipschitzWith_radialRetraction hR.le).continuous
  have hK' : IsCompact (closure ((radialRetraction R ∘ T) '' closedBall 0 R)) := by
    refine (hK.image hr).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hK.image hr).isClosed)
    rw [image_comp]
    exact image_mono subset_closure
  obtain ⟨v, hv, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn isClosed_closedBall
    (convex_closedBall 0 R) (nonempty_closedBall.2 hR.le) (hr.comp_continuousOn hT)
    (fun x _ ↦ mapsTo_radialRetraction hR.le (mem_univ (T x))) hK'
  have hRv : radialRetraction R (T v) = v := hfix.eq
  refine ⟨v, hv, ?_⟩
  by_cases hTv : ‖T v‖ ≤ R
  · rwa [radialRetraction_of_norm_le hTv] at hRv
  -- Otherwise `v` is the retraction of `T v` to the sphere, which the boundary condition excludes.
  replace hTv := not_le.1 hTv
  have hpos : 0 < ‖T v‖ := hR.trans hTv
  have hv' : v = (R / ‖T v‖) • T v := by
    rw [radialRetraction_def, min_eq_right ((div_le_one hpos).2 hTv.le)] at hRv
    exact hRv.symm
  have hnorm : ‖v‖ = R := by
    rw [← hRv, norm_radialRetraction hR.le, min_eq_right hTv.le]
  exact absurd hv' (hbd v hnorm _ ⟨div_pos hR hpos, (div_lt_one hpos).2 hTv⟩)

/-- **Schaefer's fixed-point theorem**: a compact map `T` of a real normed space (continuous,
sending bounded sets to sets with compact closure; `TauCeti.IsCompactMap`) has a fixed point,
provided the solutions `u` of `u = θ • T u` with `0 < θ < 1` form a bounded set. The classical
a priori bound over `0 ≤ θ ≤ 1` implies this hypothesis. -/
theorem schaeferFixedPoint {T : E → E} (hT : IsCompactMap T)
    (hbd : Bornology.IsBounded {u | ∃ θ ∈ Ioo (0 : ℝ) 1, u = θ • T u}) :
    ∃ u, IsFixedPt T u := by
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall 0
  set R := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  obtain ⟨u, -, hu⟩ := leraySchauderFixedPoint_closedBall hR hT.continuous.continuousOn
    (hT.isCompact_closure_image isBounded_closedBall) fun u hu θ hθ hθu ↦ by
      have : ‖u‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ ⟨θ, hθ, hθu⟩)
      linarith [le_max_left R₀ 0]
  exact ⟨u, hu⟩

/-- **Compactness of the deformed fixed points**: let `T` be a continuous map of a real normed
space with relatively compact range. For every compact set `s` of parameters, the solutions `u`
of `u = θ • T u` with `θ ∈ s` form a compact set. For `s = Icc 0 1` this gives the a priori bound
of Schaefer's theorem (`TauCeti.schaeferFixedPoint`). -/
theorem isCompact_setOf_eq_smul {T : E → E} (hT : Continuous T)
    (hK : IsCompact (closure (range T))) {s : Set ℝ} (hs : IsCompact s) :
    IsCompact {u | ∃ θ ∈ s, u = θ • T u} := by
  -- The pairs `(θ, u)` form a closed subset of a compact set, since `u = θ • T u` lies in the
  -- image of `s ×ˢ closure (range T)` under scalar multiplication.
  have hP : IsCompact {p : ℝ × E | p.1 ∈ s ∧ p.2 = p.1 • T p.2} := by
    refine (hs.prod ((hs.prod hK).image continuous_smul)).of_isClosed_subset
      ((hs.isClosed.preimage continuous_fst).inter
        (isClosed_eq continuous_snd (continuous_fst.smul (hT.comp continuous_snd)))) ?_
    rintro ⟨θ, u⟩ ⟨hθ, hu⟩
    exact ⟨hθ, (θ, T u), ⟨hθ, subset_closure (mem_range_self u)⟩, hu.symm⟩
  convert hP.image continuous_snd using 1
  ext u
  constructor
  · rintro ⟨θ, hθ, hu⟩
    exact ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  · rintro ⟨⟨θ, w⟩, ⟨hθ, hw⟩, rfl⟩
    exact ⟨θ, hθ, hw⟩

end TauCeti
