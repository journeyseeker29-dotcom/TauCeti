/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.InwardSemiflow.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Interval
public import TauCeti.Geometry.Manifold.VectorField.Rescale
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.BoundedSpeed
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Forward semiflows of strictly inward vector fields on manifolds with corners

A `C¹` vector field on a manifold with corners that is strictly inward at every point has, through
each point, a unique forward integral curve. Read in an extended chart the field becomes a strictly
inward field on the range of the model, so the convex-model forward semiflow supplies local
existence, uniqueness, joint continuity and joint smoothness. The resulting maximal forward
semiflow on the manifold enters the interior at every positive time and remains there.

When a proper real function changes at a uniformly bounded rate along the field, every forward
trajectory is defined for all nonnegative times. Combined with the existence of a strictly inward
field of bounded exhaustion speed, this yields a globally defined jointly smooth inward semiflow
on every Hausdorff σ-compact finite-dimensional manifold with corners.

## Main definitions

* `TauCeti.chartVectorField`: the coordinate expression of a vector field in an extended chart.
* `TauCeti.inwardSemiflowInterval`, `TauCeti.inwardSemiflowDomain`, `TauCeti.inwardSemiflow`:
  the maximal forward interval, joint domain, and maximal forward semiflow of a vector field.

## Main results

* `TauCeti.exists_local_inward_integralCurve`: uniform local existence of forward integral curves
  of a strictly inward `C^∞` field.
* `TauCeti.IsMIntegralCurveOn.eqOn_inwardSemiflow`: uniqueness of forward integral curves.
* `TauCeti.inwardSemiflow_mem_interior`: the semiflow enters the interior at positive time.
* `TauCeti.inwardSemiflowInterval_eq_Ici_of_abs_mvfderiv_le`: global forward existence under a
  bounded exhaustion speed.
* `TauCeti.contMDiffOn_inwardSemiflow_of_forall_Ici`: joint smoothness of a global
  forward semiflow.
* `TauCeti.exists_smooth_inward_deformation`: smooth deformation into the intrinsic interior.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorems 9.12, 9.16
  and 9.24–9.26.
-/

public section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology NNReal

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The coordinate field in an extended chart -/

/-- The coordinate expression of a vector field `X` in the extended chart at `x₀`. At the chart
image of a point `y` of the chart source this is the tangent coordinate change of `X y` into the
chart at `x₀`. -/
noncomputable def chartVectorField [IsManifold I 1 M] (X : (x : M) → TangentSpace I x) (x₀ : M)
    (z : E) : E :=
  tangentCoordChange I ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
    (X ((extChartAt I x₀).symm z))

/-- At the chart image of a point of the chart source, the coordinate field is the tangent
coordinate change of the original field. -/
theorem chartVectorField_extChartAt [IsManifold I 1 M] {X : (x : M) → TangentSpace I x} {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) :
    chartVectorField X x₀ (extChartAt I x₀ y) = tangentCoordChange I y x₀ y (X y) := by
  rw [chartVectorField, (extChartAt I x₀).left_inv hy]

/-- The open set of model points consisting of the chart target together with the complement of
the model range. Its intersection with the model range is the chart target. -/
noncomputable def chartTargetUnionComplRange (x₀ : M) : Set E :=
  (extChartAt I x₀).target ∪ (range I)ᶜ

theorem isOpen_chartTargetUnionComplRange (x₀ : M) : IsOpen (chartTargetUnionComplRange (I := I) x₀) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with hy | hy
  · exact extChartAt_target_union_compl_range_mem_nhds_of_mem hy
  · exact mem_of_superset (I.isClosed_range.isOpen_compl.mem_nhds hy) subset_union_right

theorem chartTargetUnionComplRange_inter_range (x₀ : M) :
    chartTargetUnionComplRange (I := I) x₀ ∩ range I = (extChartAt I x₀).target := by
  ext z
  constructor
  · rintro ⟨hz | hz, hzI⟩
    · exact hz
    · exact (hz hzI).elim
  · intro hz
    exact ⟨Or.inl hz, extChartAt_target_subset_range x₀ hz⟩

/-- The coordinate field of a `C^n` vector field is `C^n` on the chart target, for `n + 1` at most
the manifold regularity. -/
theorem contDiffOn_chartVectorField {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
    {X : (x : M) → TangentSpace I x} {x₀ : M}
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    ContDiffOn ℝ n (chartVectorField X x₀) (extChartAt I x₀).target := by
  have hcoord := Manifold.contDiffOn_trivializationAt_extChartAt_symm (n := n) X x₀
    (V := univ) hX.contMDiffOn
  refine (hcoord.mono (by simp)).congr fun z _ ↦ ?_
  simp only [chartVectorField]
  exact (TangentBundle.trivializationAt_snd_eq_tangentCoordChange (X _)).symm

/-- A strictly inward vector field remains strictly inward after reading it in an extended chart. -/
theorem chartVectorField_mem_strictInwardCone [IsManifold I 1 M]
    {X : (x : M) → TangentSpace I x} {x₀ : M}
    (hX : ∀ x, X x ∈ strictInwardTangentCone I x) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    chartVectorField X x₀ z ∈ strictInwardCone (range I) z := by
  have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hz
  have hxin : X ((extChartAt I x₀).symm z) ∈
      strictInwardTangentCone I ((extChartAt I x₀).symm z) :=
    hX _
  rw [mem_strictInwardTangentCone_iff_tangentCoordChange hy,
    (extChartAt I x₀).right_inv hz] at hxin
  convert hxin
  rfl

/-! ### Local existence of forward integral curves -/

variable [IsManifold I ∞ M]

local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
local instance : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)

/-- An open set of the model whose intersection with the model range is the chart target, together
with `C^∞` regularity and strict inwardness of the coordinate field on that intersection. -/
theorem exists_chartVectorField_contDiffOn_strictInward
    {X : (x : M) → TangentSpace I x} {x₀ : M}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) :
    ∃ U : Set E, IsOpen U ∧ U ∩ range I = (extChartAt I x₀).target ∧
      ContDiffOn ℝ ∞ (chartVectorField X x₀) (U ∩ range I) ∧
      ∀ z ∈ U ∩ range I, chartVectorField X x₀ z ∈ strictInwardCone (range I) z := by
  refine ⟨chartTargetUnionComplRange (I := I) x₀, isOpen_chartTargetUnionComplRange x₀,
    chartTargetUnionComplRange_inter_range x₀, ?_, ?_⟩
  · simpa [chartTargetUnionComplRange_inter_range] using
      (contDiffOn_chartVectorField (n := ∞) hX (x₀ := x₀))
  · intro z hz
    rw [chartTargetUnionComplRange_inter_range] at hz
    exact chartVectorField_mem_strictInwardCone hXin hz

/-- **Uniform local existence of forward integral curves of a strictly inward field.** Near each
point there is a neighbourhood and a positive time on which the convex-model forward semiflow of
the coordinate field, pulled back by the inverse chart, is a jointly continuous family of forward
integral curves. -/
theorem exists_local_inward_integralCurve [CompleteSpace E]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) (x₀ : M) :
    ∃ r > 0, ∃ τ > 0,
      ball (extChartAt I x₀ x₀) r ∩ range I ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ ball (extChartAt I x₀ x₀) r ∩ range I,
        Ico 0 (2 * τ) ⊆
          forwardSemiflowInterval (chartVectorField X x₀) (extChartAt I x₀).target y) ∧
      ContinuousOn
        (uncurry (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target))
        (Icc 0 τ ×ˢ (ball (extChartAt I x₀ x₀) r ∩ range I)) ∧
      ∀ y ∈ ball (extChartAt I x₀ x₀) r ∩ range I, ∀ t ∈ Ico 0 (2 * τ),
        (extChartAt I x₀).symm
            (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y) ∈
          (extChartAt I x₀).source := by
  obtain ⟨U, hU, hUrange, hXchart, hXinChart⟩ :=
    exists_chartVectorField_contDiffOn_strictInward (x₀ := x₀) hX hXin
  have hxU : extChartAt I x₀ x₀ ∈ U ∩ range I := by
    rw [hUrange]
    exact mem_extChartAt_target x₀
  have hX1 : ContDiffOn ℝ 1 (chartVectorField X x₀) (U ∩ range I) :=
    hXchart.of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)
  have hLip : LocallyLipschitzOn (U ∩ range I) (chartVectorField X x₀) :=
    I.convex_range.locallyLipschitzOn_inter_of_contDiffOn hU hX1
  obtain ⟨r, hr, τ, hτ, _, h2rU, _, hsub, _, _, _, hcont⟩ :=
    I.convex_range.exists_local_forwardSemiflow_continuousOn hU hLip hxU (hXinChart _ hxU)
  refine ⟨r, hr, τ, hτ, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hUrange]
    exact ⟨(ball_subset_ball (by linarith : r ≤ 2 * r)).trans h2rU hy.1, hy.2⟩
  · intro y hy
    simpa [hUrange] using hsub y (by simpa [hUrange] using hy)
  · simpa [hUrange] using hcont
  · intro y hy t ht
    have hmemt :
        forwardSemiflow (chartVectorField X x₀) (U ∩ range I) t y ∈ U ∩ range I :=
      forwardSemiflow_mem (hsub y (by simpa [hUrange] using hy) ht)
    have : forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y ∈
        (extChartAt I x₀).target := by
      simpa [hUrange] using hmemt
    exact (extChartAt I x₀).map_target this

/-- The inverse-chart pullback of a local chart semiflow is a forward integral curve of the
original field. -/
theorem isMIntegralCurveOn_extChartAt_symm_forwardSemiflow [CompleteSpace E]
    {X : (x : M) → TangentSpace I x} {x₀ : M} {y : E} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x)
    (_hy : y ∈ (extChartAt I x₀).target)
    (hsub : Ico 0 b ⊆
      forwardSemiflowInterval (chartVectorField X x₀) (extChartAt I x₀).target y) :
    IsMIntegralCurveOn
      (fun t ↦ (extChartAt I x₀).symm
        (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y))
      X (Ico 0 b) := by
  obtain ⟨U, hU, hUrange, hXchart, _⟩ :=
    exists_chartVectorField_contDiffOn_strictInward (x₀ := x₀) hX hXin
  have hLip : LocallyLipschitzOn (extChartAt I x₀).target (chartVectorField X x₀) := by
    have hX1 : ContDiffOn ℝ 1 (chartVectorField X x₀) (U ∩ range I) :=
      hXchart.of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)
    simpa [hUrange] using I.convex_range.locallyLipschitzOn_inter_of_contDiffOn hU hX1
  refine IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt (x₀ := x₀) ?_ ?_
  · intro t ht
    have htmem := hsub ht
    have hderiv := hLip.hasDerivWithinAt_forwardSemiflow_Ico hsub ht
    have hmem : forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y ∈
        (extChartAt I x₀).target :=
      forwardSemiflow_mem htmem
    simpa [chartVectorField, (extChartAt I x₀).right_inv hmem] using hderiv
  · intro t ht
    exact forwardSemiflow_mem (hsub ht)

/-- The coordinate field of a `C^∞` vector field is locally Lipschitz on the chart target. -/
theorem locallyLipschitzOn_chartVectorField [CompleteSpace E]
    {X : (x : M) → TangentSpace I x} {x₀ : M}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) :
    LocallyLipschitzOn (extChartAt I x₀).target (chartVectorField X x₀) := by
  obtain ⟨U, hU, hUrange, hXchart, _⟩ :=
    exists_chartVectorField_contDiffOn_strictInward (x₀ := x₀) hX hXin
  have hX1 : ContDiffOn ℝ 1 (chartVectorField X x₀) (U ∩ range I) :=
    hXchart.of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)
  simpa [hUrange] using I.convex_range.locallyLipschitzOn_inter_of_contDiffOn hU hX1

/-- A local chart pullback of the inward semiflow enters the interior at every positive time. -/
theorem extChartAt_symm_forwardSemiflow_mem_interior
    {X : (x : M) → TangentSpace I x} {x₀ : M} {y : E} {t : ℝ}
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x)
    (_hy : y ∈ (extChartAt I x₀).target)
    (ht : t ∈ forwardSemiflowInterval (chartVectorField X x₀) (extChartAt I x₀).target y)
    (htpos : 0 < t) :
    (extChartAt I x₀).symm
        (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y) ∈
      I.interior M := by
  have hmem := I.convex_range.forwardSemiflow_mem_interior
    (S := (extChartAt I x₀).target) (X := chartVectorField X x₀) (x := y)
    (by intro z hz; exact extChartAt_target_subset_range x₀ hz)
    (fun z hz ↦ chartVectorField_mem_strictInwardCone hXin hz) ht htpos
  have htarget : forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y ∈
      (extChartAt I x₀).target :=
    forwardSemiflow_mem ht
  exact (ModelWithCorners.isInteriorPoint_extChartAt_symm_iff (I := I) (k := ∞) (by simp) x₀
    htarget).2 hmem

/-- A local chart pullback of the inward semiflow stays in the interior when the initial point is
interior. -/
theorem extChartAt_symm_forwardSemiflow_mem_interior_of_mem_interior
    {X : (x : M) → TangentSpace I x} {x₀ : M} {y : E} {t : ℝ}
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x)
    (_hy : y ∈ (extChartAt I x₀).target) (hyint : y ∈ interior (range I))
    (ht : t ∈ forwardSemiflowInterval (chartVectorField X x₀) (extChartAt I x₀).target y) :
    (extChartAt I x₀).symm
        (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y) ∈
      I.interior M := by
  have hmem := I.convex_range.forwardSemiflow_mem_interior_of_mem_interior
    (S := (extChartAt I x₀).target) (X := chartVectorField X x₀) (x := y)
    (by intro z hz; exact extChartAt_target_subset_range x₀ hz)
    (fun z hz ↦ chartVectorField_mem_strictInwardCone hXin hz) hyint ht
  have htarget : forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t y ∈
      (extChartAt I x₀).target :=
    forwardSemiflow_mem ht
  exact (ModelWithCorners.isInteriorPoint_extChartAt_symm_iff (I := I) (k := ∞) (by simp) x₀
    htarget).2 hmem

/-! ### Local forward integral curves on the manifold -/

variable [CompleteSpace E]

/-- **Local existence of a forward integral curve** of a strictly inward `C^∞` field, including at
boundary and corner points. -/
theorem exists_isMIntegralCurveOn_Ico
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) (x : M) :
    ∃ τ > 0, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ico 0 τ) ∧
      MapsTo γ (Ioo 0 τ) (I.interior M) := by
  obtain ⟨r, hr, τ, hτ, hball, hsub, _, _⟩ := exists_local_inward_integralCurve hX hXin x
  let y := extChartAt I x x
  have hy : y ∈ ball y r ∩ range I :=
    ⟨mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
  refine ⟨2 * τ, by positivity,
    fun t ↦ (extChartAt I x).symm
      (forwardSemiflow (chartVectorField X x) (extChartAt I x).target t y), ?_, ?_, ?_⟩
  · simp only [forwardSemiflow_zero, y]
    exact (extChartAt I x).left_inv (mem_extChartAt_source x)
  · exact isMIntegralCurveOn_extChartAt_symm_forwardSemiflow hX hXin (hball hy) (hsub y hy)
  · intro t ht
    exact extChartAt_symm_forwardSemiflow_mem_interior hXin (hball hy) (hsub y hy ⟨ht.1.le, ht.2⟩)
      ht.1

/-- **Uniform local existence of forward integral curves** near a point, for a strictly inward
`C^∞` field. -/
theorem exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ico
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ τ > 0, ∀ x ∈ U, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurveOn γ X (Ico 0 τ) ∧ MapsTo γ (Ioo 0 τ) (I.interior M) := by
  obtain ⟨r, hr, τ, hτ, hball, hsub, _, _⟩ := exists_local_inward_integralCurve hX hXin x₀
  let U := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) r
  have hU : U ∈ 𝓝 x₀ :=
    inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds _ hr))
  refine ⟨U, hU, 2 * τ, by positivity, fun x hx ↦ ?_⟩
  have hy : extChartAt I x₀ x ∈ ball (extChartAt I x₀ x₀) r ∩ range I :=
    ⟨hx.2, extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx.1)⟩
  refine ⟨fun t ↦ (extChartAt I x₀).symm
      (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t (extChartAt I x₀ x)),
    ?_, isMIntegralCurveOn_extChartAt_symm_forwardSemiflow hX hXin (hball hy) (hsub _ hy), ?_⟩
  · simp only [forwardSemiflow_zero]
    exact (extChartAt I x₀).left_inv hx.1
  · intro t ht
    exact extChartAt_symm_forwardSemiflow_mem_interior hXin (hball hy)
      (hsub _ hy ⟨ht.1.le, ht.2⟩) ht.1

/-! ### The maximal forward interval and semiflow -/

/-- **The maximal forward interval** of a vector field through `x`: times lying in some `[0, b)`
that carries a forward integral curve starting at `x`. -/
def inwardSemiflowInterval (X : (x : M) → TangentSpace I x) (x : M) : Set ℝ :=
  {t | ∃ γ : ℝ → M, ∃ b > (0 : ℝ), t ∈ Ico 0 b ∧ γ 0 = x ∧ IsMIntegralCurveOn γ X (Ico 0 b)}

/-- The joint domain of the maximal forward semiflow. -/
def inwardSemiflowDomain (X : (x : M) → TangentSpace I x) : Set (ℝ × M) :=
  {p | p.1 ∈ inwardSemiflowInterval X p.2}

open Classical in
/-- **The maximal forward semiflow** of `X`. On the maximal interval it evaluates a chosen
integral curve; elsewhere it returns the junk value `x`. -/
noncomputable def inwardSemiflow (X : (x : M) → TangentSpace I x) (t : ℝ) (x : M) : M :=
  if ht : t ∈ inwardSemiflowInterval X x then ht.choose t else x

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem mem_inwardSemiflowInterval_iff {X : (x : M) → TangentSpace I x} {x : M} {t : ℝ} :
    t ∈ inwardSemiflowInterval X x ↔
      ∃ γ : ℝ → M, ∃ b > (0 : ℝ), t ∈ Ico 0 b ∧ γ 0 = x ∧
        IsMIntegralCurveOn γ X (Ico 0 b) :=
  Iff.rfl

omit [IsManifold I ∞ M] [CompleteSpace E] in
@[simp]
theorem mem_inwardSemiflowDomain_iff {X : (x : M) → TangentSpace I x} {p : ℝ × M} :
    p ∈ inwardSemiflowDomain X ↔ p.1 ∈ inwardSemiflowInterval X p.2 :=
  Iff.rfl

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem nonneg_of_mem_inwardSemiflowInterval {X : (x : M) → TangentSpace I x} {x : M} {t : ℝ}
    (ht : t ∈ inwardSemiflowInterval X x) : 0 ≤ t :=
  let ⟨_, _, _, htI, _⟩ := mem_inwardSemiflowInterval_iff.mp ht; htI.1

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem Ico_subset_inwardSemiflowInterval {X : (x : M) → TangentSpace I x} {x : M}
    {γ : ℝ → M} {b : ℝ} (hb : 0 < b) (h0 : γ 0 = x) (hγ : IsMIntegralCurveOn γ X (Ico 0 b)) :
    Ico 0 b ⊆ inwardSemiflowInterval X x :=
  fun _ ht ↦ mem_inwardSemiflowInterval_iff.mpr ⟨γ, b, hb, ht, h0, hγ⟩

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem exists_Ico_subset_of_mem_inwardSemiflowInterval
    {X : (x : M) → TangentSpace I x} {x : M} {t : ℝ}
    (ht : t ∈ inwardSemiflowInterval X x) :
    ∃ b > t, Ico 0 b ⊆ inwardSemiflowInterval X x :=
  let ⟨_, b, hb, htI, h0, hγ⟩ := mem_inwardSemiflowInterval_iff.mp ht
  ⟨b, htI.2, Ico_subset_inwardSemiflowInterval hb h0 hγ⟩

/-- A strictly inward `C^∞` field has `0` in every maximal forward interval. -/
theorem zero_mem_inwardSemiflowInterval
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) (x : M) :
    (0 : ℝ) ∈ inwardSemiflowInterval X x := by
  obtain ⟨τ, hτ, γ, hγ0, hγ, _⟩ := exists_isMIntegralCurveOn_Ico hX hXin x
  exact Ico_subset_inwardSemiflowInterval hτ hγ0 hγ ⟨le_rfl, hτ⟩

omit [IsManifold I ∞ M] [CompleteSpace E] in
@[simp]
theorem inwardSemiflow_zero (X : (x : M) → TangentSpace I x) (x : M)
    (h0 : (0 : ℝ) ∈ inwardSemiflowInterval X x) : inwardSemiflow X 0 x = x := by
  classical
  simp only [inwardSemiflow, dite_eq_left h0]
  exact h0.choose_spec.choose_spec.2.2.1

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem inwardSemiflow_of_notMem {X : (x : M) → TangentSpace I x} {t : ℝ} {x : M}
    (ht : t ∉ inwardSemiflowInterval X x) : inwardSemiflow X t x = x := by
  classical simp [inwardSemiflow, ht]

/-! ### Uniqueness -/

variable [T2Space M]

omit [CompleteSpace E] in
/-- Forward integral curves of a `C^∞` field on a Hausdorff manifold are unique. -/
theorem IsMIntegralCurveOn.eqOn_Ico_of_contMDiff
    {X : (x : M) → TangentSpace I x} {γ δ : ℝ → M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hb : 0 < b) (hγ : IsMIntegralCurveOn γ X (Ico 0 b))
    (hδ : IsMIntegralCurveOn δ X (Ico 0 b)) (h0 : γ 0 = δ 0) :
    EqOn γ δ (Ico 0 b) :=
  hγ.eqOn_of_isPreconnected hδ isPreconnected_Ico (left_mem_Ico.2 hb)
    (fun _ _ ↦ (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)).contMDiffAt) h0

omit [CompleteSpace E] in
/-- On a Hausdorff manifold, the maximal forward semiflow of a `C^∞` field agrees with every
forward integral curve on the common interval. -/
theorem IsMIntegralCurveOn.eqOn_inwardSemiflow
    {X : (x : M) → TangentSpace I x} {γ : ℝ → M} {b : ℝ} {x : M}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hb : 0 < b) (h0 : γ 0 = x) (hγ : IsMIntegralCurveOn γ X (Ico 0 b)) :
    EqOn γ (fun t ↦ inwardSemiflow X t x) (Ico 0 b) := by
  intro t ht
  have htmem : t ∈ inwardSemiflowInterval X x :=
    Ico_subset_inwardSemiflowInterval hb h0 hγ ht
  classical
  simp only [inwardSemiflow, dite_eq_left htmem]
  obtain ⟨b', hb', htI, h0', hγ'⟩ := htmem.choose_spec
  have hmin : 0 < min b b' := lt_min hb hb'
  have heq := IsMIntegralCurveOn.eqOn_Ico_of_contMDiff hX hmin
    (hγ.mono (Ico_subset_Ico_right (min_le_left _ _)))
    (hγ'.mono (Ico_subset_Ico_right (min_le_right _ _))) (h0.trans h0'.symm)
  exact heq ⟨ht.1, lt_min ht.2 htI.2⟩

omit [CompleteSpace E] in
/-- The maximal forward semiflow is itself a forward integral curve on every interval of
existence. -/
theorem isMIntegralCurveOn_inwardSemiflow
    {X : (x : M) → TangentSpace I x} {x : M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hsub : Ico 0 b ⊆ inwardSemiflowInterval X x) (_hb : 0 < b) :
    IsMIntegralCurveOn (fun t ↦ inwardSemiflow X t x) X (Ico 0 b) := by
  refine IsMIntegralCurveOn.of_forall_mem_nhdsWithin fun t ht ↦ ?_
  obtain ⟨γ, d, hd, htI, hγ0, hγ⟩ := mem_inwardSemiflowInterval_iff.mp (hsub ht)
  have hnhds : Ico 0 d ∈ 𝓝[Ico 0 b] t :=
    mem_nhdsWithin.2 ⟨Iio d, isOpen_Iio, htI.2, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
  have heq : EqOn (fun s ↦ inwardSemiflow X s x) γ (Ico 0 d) :=
    (IsMIntegralCurveOn.eqOn_inwardSemiflow hX hd hγ0 hγ).symm
  refine ⟨Ico 0 d ∩ Ico 0 b, inter_mem hnhds self_mem_nhdsWithin, ⟨htI, ht⟩, ?_⟩
  exact (hγ.mono inter_subset_left).congr fun s hs ↦ heq hs.1

omit [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] in
/-- Restarting a forward integral curve and gluing produces a longer forward integral curve. -/
theorem IsMIntegralCurveOn.glue_forward
    {X : (x : M) → TangentSpace I x} {γ δ : ℝ → M} {b t₁ ε ε' : ℝ}
    (ht₁ : t₁ ∈ Ico 0 b) (hε' : 0 < ε') (hεε : ε' < ε)
    (hγ : IsMIntegralCurveOn γ X (Ico 0 b))
    (hδ0 : δ 0 = γ t₁) (hδ : IsMIntegralCurveOn δ X (Ico 0 ε)) :
    ∃ η : ℝ → M, η 0 = γ 0 ∧ IsMIntegralCurveOn η X (Ico 0 (t₁ + ε')) ∧
      (∀ u ≤ t₁, η u = γ u) ∧ ∀ u, t₁ < u → η u = δ (u - t₁) := by
  let η : ℝ → M := fun t ↦ if t ≤ t₁ then γ t else δ (t - t₁)
  have hηγ : EqOn η γ (Icc 0 t₁) := fun t ht ↦ ite_eq_left ht.2
  have hηδ : EqOn η (δ ∘ (· + -t₁)) (Icc t₁ (t₁ + ε')) := by
    intro t ht
    by_cases hle : t ≤ t₁
    · have htEq : t = t₁ := le_antisymm hle ht.1
      simp [η, htEq, hδ0]
    · simp [η, hle, sub_eq_add_neg]
  have hγIcc : IsMIntegralCurveOn γ X (Icc 0 t₁) :=
    hγ.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hδε : Icc 0 ε' ⊆ Ico 0 ε := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hεε⟩
  have hδIcc : IsMIntegralCurveOn (δ ∘ (· + -t₁)) X (Icc t₁ (t₁ + ε')) := by
    refine (IsMIntegralCurveOn.comp_add (IsMIntegralCurveOn.mono hδ hδε) (-t₁)).mono fun t ht ↦ ?_
    simp only [mem_ofPred_eq, mem_Icc] at ht ⊢
    constructor <;> linarith
  have hη1 : IsMIntegralCurveOn η X (Icc 0 t₁) := hγIcc.congr hηγ
  have hη2 : IsMIntegralCurveOn η X (Icc t₁ (t₁ + ε')) := hδIcc.congr hηδ
  have hηIcc : IsMIntegralCurveOn η X (Icc 0 (t₁ + ε')) := by
    have := hη1.union_of_isClosed hη2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc ht₁.1 (le_add_of_nonneg_right hε'.le)] at this
  refine ⟨η, ?_, hηIcc.mono Ico_subset_Icc_self, fun u hu ↦ ite_eq_left hu, fun u hu ↦ ?_⟩
  · simp [η, ht₁.1]
  · simp [η, not_le.2 hu]

/-! ### The cocycle law and interior entry -/

omit [CompleteSpace E] in
/-- **The cocycle law of the inward semiflow.** -/
theorem inwardSemiflow_add
    {X : (x : M) → TangentSpace I x} {x : M} {s t : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hs : s ∈ inwardSemiflowInterval X x)
    (ht : t ∈ inwardSemiflowInterval X (inwardSemiflow X s x)) :
    t + s ∈ inwardSemiflowInterval X x ∧
      inwardSemiflow X (t + s) x = inwardSemiflow X t (inwardSemiflow X s x) := by
  have hs0 := nonneg_of_mem_inwardSemiflowInterval hs
  have ht0 := nonneg_of_mem_inwardSemiflowInterval ht
  obtain ⟨b, hb, hsb⟩ := exists_Ico_subset_of_mem_inwardSemiflowInterval hs
  obtain ⟨c, hc, htc⟩ := exists_Ico_subset_of_mem_inwardSemiflowInterval ht
  have hb0 : 0 < b := hs0.trans_lt hb
  have hc0 : 0 < c := ht0.trans_lt hc
  have hγ := isMIntegralCurveOn_inwardSemiflow hX hsb hb0
  have hδ := isMIntegralCurveOn_inwardSemiflow hX htc hc0
  have hx0 : inwardSemiflow X 0 x = x := inwardSemiflow_zero _ _ (hsb ⟨le_rfl, hb0⟩)
  have hδ0 : inwardSemiflow X 0 (inwardSemiflow X s x) = inwardSemiflow X s x :=
    inwardSemiflow_zero _ _ (htc ⟨le_rfl, hc0⟩)
  let ε' := (t + c) / 2
  have hε'0 : 0 < ε' := div_pos (by linarith) (by norm_num)
  have hε'c : ε' < c := by
    change (t + c) / 2 < c
    linarith
  have htε' : t < ε' := by
    change t < (t + c) / 2
    linarith
  obtain ⟨η, hη0, hη, hηγ, hηδ⟩ :=
    IsMIntegralCurveOn.glue_forward ⟨hs0, hb⟩ hε'0 hε'c hγ hδ0 hδ
  have hη0' : η 0 = x := hη0.trans hx0
  have hsc : 0 < s + ε' := add_pos_of_nonneg_of_pos hs0 hε'0
  have hmem : t + s ∈ Ico 0 (s + ε') := ⟨add_nonneg ht0 hs0, by linarith⟩
  have hts : t + s ∈ inwardSemiflowInterval X x :=
    Ico_subset_inwardSemiflowInterval hsc hη0' hη hmem
  refine ⟨hts, ?_⟩
  have heqη := IsMIntegralCurveOn.eqOn_inwardSemiflow hX hsc hη0' hη
  have hηval : η (t + s) = inwardSemiflow X t (inwardSemiflow X s x) := by
    by_cases hle : t + s ≤ s
    · have htzero : t = 0 := le_antisymm (by linarith) ht0
      subst htzero
      simpa [hδ0] using hηγ s le_rfl
    · simpa [add_sub_cancel_right] using hηδ (t + s) (not_le.1 hle)
  exact (heqη hmem).symm.trans hηval

omit [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] in
/-- If `t` lies in the maximal forward interval through `x`, so does every earlier nonnegative
time. -/
theorem mem_inwardSemiflowInterval_of_le
    {X : (x : M) → TangentSpace I x} {x : M} {s t : ℝ}
    (ht : t ∈ inwardSemiflowInterval X x) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    s ∈ inwardSemiflowInterval X x :=
  let ⟨_, hb, hsub⟩ := exists_Ico_subset_of_mem_inwardSemiflowInterval ht
  hsub ⟨hs0, hst.trans_lt hb⟩

omit [CompleteSpace E] in
/-- Restarting the maximal forward semiflow at time `s` produces the remaining interval of the
original curve. -/
theorem sub_mem_inwardSemiflowInterval
    {X : (x : M) → TangentSpace I x} {x : M} {s t : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hs : s ∈ inwardSemiflowInterval X x) (ht : t ∈ inwardSemiflowInterval X x) (hst : s ≤ t) :
    t - s ∈ inwardSemiflowInterval X (inwardSemiflow X s x) := by
  have hs0 := nonneg_of_mem_inwardSemiflowInterval hs
  obtain ⟨b, hb, hsb⟩ := exists_Ico_subset_of_mem_inwardSemiflowInterval ht
  have hb0 : 0 < b := (nonneg_of_mem_inwardSemiflowInterval ht).trans_lt hb
  have hsb' : s < b := hst.trans_lt hb
  have hcurve := isMIntegralCurveOn_inwardSemiflow hX hsb hb0
  have hrestart : IsMIntegralCurveOn (fun u ↦ inwardSemiflow X (u + s) x) X (Ico 0 (b - s)) :=
    (hcurve.comp_add s).mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h0 : inwardSemiflow X (0 + s) x = inwardSemiflow X s x := by simp
  exact Ico_subset_inwardSemiflowInterval (sub_pos.2 hsb') h0 hrestart
    ⟨sub_nonneg.2 hst, sub_lt_sub_right hb s⟩

/-- From an interior point, the maximal forward semiflow remains in the interior for a short
positive time. -/
theorem exists_pos_forall_inwardSemiflow_mem_interior_of_mem_interior
    {X : (x : M) → TangentSpace I x} {x : M}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hXin : ∀ y, X y ∈ strictInwardTangentCone I y) (hx : x ∈ I.interior M) :
    ∃ τ > 0, Ico 0 τ ⊆ inwardSemiflowInterval X x ∧
      ∀ t ∈ Ico 0 τ, inwardSemiflow X t x ∈ I.interior M := by
  obtain ⟨r, hr, τ, hτ, hball, hsub, _, _⟩ := exists_local_inward_integralCurve hX hXin x
  let y := extChartAt I x x
  have hy : y ∈ ball y r ∩ range I :=
    ⟨mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
  have hyint : y ∈ interior (range I) := by
    have hx' : I.IsInteriorPoint ((extChartAt I x).symm y) := by
      simpa [y, (extChartAt I x).left_inv (mem_extChartAt_source x)] using
        (show I.IsInteriorPoint x from hx)
    exact (ModelWithCorners.isInteriorPoint_extChartAt_symm_iff (I := I) (k := ∞) (by simp) x
      (mem_extChartAt_target x)).1 hx'
  let γ : ℝ → M := fun t ↦ (extChartAt I x).symm
    (forwardSemiflow (chartVectorField X x) (extChartAt I x).target t y)
  have hγ0 : γ 0 = x := by
    simp only [γ, forwardSemiflow_zero, y]
    exact (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hγ := isMIntegralCurveOn_extChartAt_symm_forwardSemiflow hX hXin (hball hy) (hsub y hy)
  have h2τ : 0 < 2 * τ := by positivity
  refine ⟨2 * τ, h2τ, Ico_subset_inwardSemiflowInterval h2τ hγ0 hγ, fun t ht ↦ ?_⟩
  have heq := IsMIntegralCurveOn.eqOn_inwardSemiflow hX h2τ hγ0 hγ ht
  have hmem := extChartAt_symm_forwardSemiflow_mem_interior_of_mem_interior hXin (hball hy) hyint
    (hsub y hy ht)
  rwa [show inwardSemiflow X t x = γ t from heq.symm]

omit [CompleteSpace E] in
/-- The maximal forward semiflow is continuous in time on every interval of existence. -/
theorem continuousOn_inwardSemiflow
    {X : (x : M) → TangentSpace I x} {x : M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hsub : Ico 0 b ⊆ inwardSemiflowInterval X x) (hb : 0 < b) :
    ContinuousOn (fun t ↦ inwardSemiflow X t x) (Ico 0 b) :=
  (isMIntegralCurveOn_inwardSemiflow hX hsub hb).continuousOn

/-- A time in the maximal interval at which the forward semiflow is not yet known to be interior
is nevertheless interior, by restarting a uniform local curve from a nearby earlier time. -/
theorem inwardSemiflow_mem_interior_of_frequently
    {X : (x : M) → TangentSpace I x} {x : M} {u₀ : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hXin : ∀ y, X y ∈ strictInwardTangentCone I y)
    (hu₀ : u₀ ∈ inwardSemiflowInterval X x) (hpos : 0 < u₀) :
    inwardSemiflow X u₀ x ∈ I.interior M := by
  obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_inwardSemiflowInterval hu₀
  have hb0 : 0 < b := (nonneg_of_mem_inwardSemiflowInterval hu₀).trans_lt hb
  have hcont := continuousOn_inwardSemiflow hX hsub hb0
  obtain ⟨U, hU, τ, hτ, hloc⟩ :=
    exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ico hX hXin (inwardSemiflow X u₀ x)
  have hcw : ContinuousWithinAt (fun v ↦ inwardSemiflow X v x) (Icc 0 u₀) u₀ :=
    (hcont.mono (Icc_subset_Ico_right hb)).continuousWithinAt
      ⟨nonneg_of_mem_inwardSemiflowInterval hu₀, le_rfl⟩
  have hcl : u₀ ∈ closure (Ico 0 u₀) := by
    rw [closure_Ico hpos.ne]
    exact ⟨nonneg_of_mem_inwardSemiflowInterval hu₀, le_rfl⟩
  have hfreq : ∃ᶠ v in 𝓝[Icc 0 u₀] u₀, v < u₀ := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.1 hcl).mono fun v hv ↦ ⟨hv.2, Ico_subset_Icc_self hv⟩
  have hev : ∀ᶠ v in 𝓝[Icc 0 u₀] u₀,
      inwardSemiflow X v x ∈ U ∧ v ∈ Ioo (max 0 (u₀ - τ / 2)) (u₀ + 1) :=
    (hcw.eventually hU).and <| eventually_nhdsWithin_of_eventually_nhds <|
      Ioo_mem_nhds (max_lt hpos (sub_lt_self _ (half_pos hτ))) (lt_add_one _)
  obtain ⟨v, ⟨hvU, hvI⟩, hvlt⟩ := (hev.and_frequently hfreq).exists
  have hv0 : 0 ≤ v := (le_max_left _ _).trans hvI.1.le
  have hgap : u₀ - v < τ := by
    have : u₀ - τ / 2 < v := (le_max_right _ _).trans_lt hvI.1
    linarith
  obtain ⟨γ, hγ0, hγ, hγint⟩ := hloc _ hvU
  let ε := min ((τ - (u₀ - v)) / 2) ((b - u₀) / 2)
  have hε0 : 0 < ε := lt_min (half_pos (sub_pos.2 hgap)) (half_pos (sub_pos.2 hb))
  have hlen : 0 < u₀ - v + ε := add_pos (sub_pos.2 hvlt) hε0
  have hlenτ : u₀ - v + ε ≤ τ := by
    have : ε ≤ (τ - (u₀ - v)) / 2 := min_le_left _ _
    linarith
  have hrestart : IsMIntegralCurveOn (fun s ↦ inwardSemiflow X (s + v) x) X
      (Ico 0 (u₀ - v + ε)) := by
    refine ((isMIntegralCurveOn_inwardSemiflow hX hsub hb0).comp_add v).mono fun s hs ↦ ?_
    constructor
    · linarith [hs.1, hv0]
    · have : ε ≤ (b - u₀) / 2 := min_le_right _ _
      linarith [hs.2]
  have heq := IsMIntegralCurveOn.eqOn_Ico_of_contMDiff hX hlen hrestart
    (hγ.mono (Ico_subset_Ico_right hlenτ)) (by simp [hγ0])
  have htime : u₀ - v ∈ Ico 0 (u₀ - v + ε) := ⟨(sub_pos.2 hvlt).le, by linarith⟩
  have : inwardSemiflow X u₀ x = γ (u₀ - v) := by
    simpa [sub_add_cancel] using heq htime
  rw [this]
  exact hγint ⟨sub_pos.2 hvlt, hgap⟩

/-- If the initial point is interior, the maximal forward semiflow stays in the interior. -/
theorem inwardSemiflow_mem_interior_of_mem_interior
    {X : (x : M) → TangentSpace I x} {x : M} {t : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hXin : ∀ y, X y ∈ strictInwardTangentCone I y)
    (hx : x ∈ I.interior M) (ht : t ∈ inwardSemiflowInterval X x) :
    inwardSemiflow X t x ∈ I.interior M := by
  let S : Set ℝ := {u | u ∈ Icc 0 t ∧ ∀ v ∈ Icc 0 u, inwardSemiflow X v x ∈ I.interior M}
  have hSne : S.Nonempty := by
    refine ⟨0, ⟨le_rfl, nonneg_of_mem_inwardSemiflowInterval ht⟩, ?_⟩
    intro v hv
    have : v = 0 := le_antisymm hv.2 hv.1
    subst this
    rwa [inwardSemiflow_zero _ _ (zero_mem_inwardSemiflowInterval hX hXin x)]
  have hSbdd : BddAbove S := ⟨t, fun u hu ↦ hu.1.2⟩
  let u₀ := sSup S
  have hu₀t : u₀ ≤ t := csSup_le hSne fun u hu ↦ hu.1.2
  have hu₀0 : 0 ≤ u₀ := le_csSup_of_le hSbdd hSne.choose_spec hSne.choose_spec.1.1
  have hu₀mem : u₀ ∈ inwardSemiflowInterval X x :=
    mem_inwardSemiflowInterval_of_le ht hu₀0 hu₀t
  have hbefore {v : ℝ} (hv0 : 0 ≤ v) (hv : v < u₀) :
      inwardSemiflow X v x ∈ I.interior M := by
    obtain ⟨u, huS, hvu⟩ := exists_lt_of_lt_csSup hSne hv
    exact huS.2 v ⟨hv0, hvu.le⟩
  have hu₀int : inwardSemiflow X u₀ x ∈ I.interior M := by
    rcases hu₀0.eq_or_lt with hzero | hpos
    · rw [← hzero, inwardSemiflow_zero _ _ (zero_mem_inwardSemiflowInterval hX hXin x)]
      exact hx
    · exact inwardSemiflow_mem_interior_of_frequently hX hXin hu₀mem hpos
  have hu₀S : u₀ ∈ S := by
    refine ⟨⟨hu₀0, hu₀t⟩, fun v hv ↦ ?_⟩
    rcases hv.2.eq_or_lt with rfl | hlt
    · exact hu₀int
    · exact hbefore hv.1 hlt
  have hu₀eq : u₀ = t := by
    refine le_antisymm hu₀t (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨τ, hτ, hτsub, hτint⟩ :=
      exists_pos_forall_inwardSemiflow_mem_interior_of_mem_interior hX hXin hu₀int
    let δ := min ((t - u₀) / 2) (τ / 2)
    have hδ0 : 0 < δ := lt_min (half_pos (sub_pos.2 hlt)) (half_pos hτ)
    have hδτ : δ < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
    have hSδ : u₀ + δ ∈ S := by
      refine ⟨⟨add_nonneg hu₀0 hδ0.le, ?_⟩, fun w hw ↦ ?_⟩
      · have : δ ≤ (t - u₀) / 2 := min_le_left _ _
        linarith
      · rcases le_or_gt w u₀ with hwu | hwu
        · exact hu₀S.2 w ⟨hw.1, hwu⟩
        · have hwδ : w - u₀ ∈ Ico 0 τ := ⟨(sub_pos.2 hwu).le, by
            have : w - u₀ ≤ δ := by linarith [hw.2]
            exact this.trans_lt hδτ⟩
          have hadd := inwardSemiflow_add hX hu₀mem (hτsub hwδ)
          have hw_eq : w = (w - u₀) + u₀ := by ring
          rw [hw_eq, hadd.2]
          exact hτint _ hwδ
    exact not_lt_of_ge (le_csSup hSbdd hSδ) (lt_add_of_pos_right _ hδ0)
  rw [← hu₀eq]
  exact hu₀int

/-- **The maximal forward semiflow enters the interior at every positive time.** -/
theorem inwardSemiflow_mem_interior
    {X : (x : M) → TangentSpace I x} {x : M} {t : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hXin : ∀ y, X y ∈ strictInwardTangentCone I y)
    (ht : t ∈ inwardSemiflowInterval X x) (htpos : 0 < t) :
    inwardSemiflow X t x ∈ I.interior M := by
  obtain ⟨τ, hτ, γ, hγ0, hγ, hγint⟩ := exists_isMIntegralCurveOn_Ico hX hXin x
  let s := min (t / 2) (τ / 2)
  have hs0 : 0 < s := lt_min (half_pos htpos) (half_pos hτ)
  have hst : s < t := (min_le_left _ _).trans_lt (half_lt_self htpos)
  have hsτ : s < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
  have hs : s ∈ inwardSemiflowInterval X x :=
    mem_inwardSemiflowInterval_of_le ht hs0.le hst.le
  have hsint : inwardSemiflow X s x ∈ I.interior M := by
    have heq := IsMIntegralCurveOn.eqOn_inwardSemiflow hX hτ hγ0 hγ ⟨hs0.le, hsτ⟩
    rw [show inwardSemiflow X s x = γ s from heq.symm]
    exact hγint ⟨hs0, hsτ⟩
  have hts := sub_mem_inwardSemiflowInterval hX hs ht hst.le
  have hadd := inwardSemiflow_add hX hs hts
  have ht_eq : t = (t - s) + s := by ring
  rw [ht_eq, hadd.2]
  exact inwardSemiflow_mem_interior_of_mem_interior hX hXin hsint hts

/-! ### Local joint smoothness -/

/-- **Uniform local joint smoothness of the inward semiflow.** Near each point there is a
neighbourhood and a positive time on which the maximal forward semiflow is jointly `C^∞`. -/
theorem exists_contMDiffOn_local_inwardSemiflow
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXin : ∀ x, X x ∈ strictInwardTangentCone I x) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ τ > 0,
      (∀ x ∈ U, Ico 0 (2 * τ) ⊆ inwardSemiflowInterval X x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ inwardSemiflow X p.1 p.2)
        (Icc 0 τ ×ˢ U) := by
  obtain ⟨Uchart, hUchart, hUrange, hXchart, hXinChart⟩ :=
    exists_chartVectorField_contDiffOn_strictInward (x₀ := x₀) hX hXin
  have hxU : extChartAt I x₀ x₀ ∈ Uchart ∩ range I := by
    rw [hUrange]
    exact mem_extChartAt_target x₀
  have hXtop : ContDiffOn ℝ (⊤ : ℕ∞) (chartVectorField X x₀) (Uchart ∩ range I) :=
    hXchart.of_le (by simp)
  obtain ⟨r, hr, τ, hτ, hballU, hsub, hCD, hmaps, -, -, -⟩ :=
    I.convex_range.exists_local_forwardSemiflow_contDiffOn hUchart (m := ⊤) le_top hXtop hxU
      (hXinChart _ hxU)
  let U := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) r
  have hU : U ∈ 𝓝 x₀ :=
    inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds _ hr))
  have hytarget {x : M} (hx : x ∈ U) :
      extChartAt I x₀ x ∈ ball (extChartAt I x₀ x₀) r ∩ range I :=
    ⟨hx.2, extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx.1)⟩
  have hball : ball (extChartAt I x₀ x₀) r ∩ range I ⊆ (extChartAt I x₀).target := by
    intro y hy
    rw [← hUrange]
    exact ⟨hballU hy.1, hy.2⟩
  have hLip : LocallyLipschitzOn (extChartAt I x₀).target (chartVectorField X x₀) :=
    locallyLipschitzOn_chartVectorField (x₀ := x₀) hX hXin
  have hsame {x : M} (hx : x ∈ U) :
      EqOn (fun t ↦ forwardSemiflow (chartVectorField X x₀) (Uchart ∩ range I) t
          (extChartAt I x₀ x))
        (fun t ↦ forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target t
          (extChartAt I x₀ x)) (Ico 0 (2 * τ)) :=
    (hLip.eqOn_forwardSemiflow_of_subset (S₁ := Uchart ∩ range I) (x := extChartAt I x₀ x)
      (by rw [hUrange])).mono (hsub _ (hytarget hx))
  have hident {x : M} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Ico 0 (2 * τ)) :
      inwardSemiflow X t x =
        (extChartAt I x₀).symm
          (forwardSemiflow (chartVectorField X x₀) (Uchart ∩ range I) t (extChartAt I x₀ x)) := by
    have hγ0 : (extChartAt I x₀).symm
        (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target 0
          (extChartAt I x₀ x)) = x := by
      simp only [forwardSemiflow_zero]
      exact (extChartAt I x₀).left_inv hx.1
    have hsubT : Ico 0 (2 * τ) ⊆
        forwardSemiflowInterval (chartVectorField X x₀) (extChartAt I x₀).target
          (extChartAt I x₀ x) := by
      simpa [hUrange] using hsub _ (hytarget hx)
    have hγ := isMIntegralCurveOn_extChartAt_symm_forwardSemiflow hX hXin
      (hball (hytarget hx)) hsubT
    have heq := IsMIntegralCurveOn.eqOn_inwardSemiflow hX (by positivity) hγ0 hγ ht
    exact heq.symm.trans (congrArg (extChartAt I x₀).symm (hsame hx ht).symm)
  refine ⟨U, hU, τ, hτ, ?_, ?_⟩
  · intro x hx
    have hγ0 : (extChartAt I x₀).symm
        (forwardSemiflow (chartVectorField X x₀) (extChartAt I x₀).target 0
          (extChartAt I x₀ x)) = x := by
      simp only [forwardSemiflow_zero]
      exact (extChartAt I x₀).left_inv hx.1
    have hsubT : Ico 0 (2 * τ) ⊆
        forwardSemiflowInterval (chartVectorField X x₀) (extChartAt I x₀).target
          (extChartAt I x₀ x) := by
      simpa [hUrange] using hsub _ (hytarget hx)
    exact Ico_subset_inwardSemiflowInterval (by positivity) hγ0
      (isMIntegralCurveOn_extChartAt_symm_forwardSemiflow hX hXin (hball (hytarget hx)) hsubT)
  · have hchart : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
        (fun p : ℝ × M ↦ (p.1, extChartAt I x₀ p.2)) (Icc 0 τ ×ˢ U) :=
      (contMDiff_fst.contMDiffOn).prodMk_space
        ((contMDiffOn_extChartAt (n := ∞) (I := I) (x := x₀)).comp contMDiff_snd.contMDiffOn
          fun p hp ↦ by
            rw [mem_preimage, ← extChartAt_source I]
            exact hp.2.1)
    have hflow : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
        (uncurry (forwardSemiflow (chartVectorField X x₀) (Uchart ∩ range I)))
        (Icc 0 τ ×ˢ (ball (extChartAt I x₀ x₀) r ∩ range I)) :=
      (hCD.of_le (by simp)).contMDiffOn
    have hmapsDom {p : ℝ × M} (hp : p ∈ Icc 0 τ ×ˢ U) :
        (p.1, extChartAt I x₀ p.2) ∈
          Icc 0 τ ×ˢ (ball (extChartAt I x₀ x₀) r ∩ range I) :=
      ⟨hp.1, hytarget hp.2⟩
    have hcomp := hflow.comp hchart fun p hp ↦ hmapsDom hp
    have hmapsT : MapsTo
        (fun p : ℝ × M ↦
          uncurry (forwardSemiflow (chartVectorField X x₀) (Uchart ∩ range I))
            (p.1, extChartAt I x₀ p.2))
        (Icc 0 τ ×ˢ U) (extChartAt I x₀).target := by
      intro p hp
      have hmem := hmaps (hmapsDom hp)
      rwa [← hUrange]
    have hsymm := (contMDiffOn_extChartAt_symm (n := ∞) x₀).comp hcomp hmapsT
    refine hsymm.congr fun p hp ↦ ?_
    exact hident hp.2 ⟨hp.1.1, hp.1.2.trans_lt (lt_two_mul_self hτ)⟩

/-! ### Forward escape and global existence -/

/-- If the maximal forward semiflow clusters at a point as time approaches a finite endpoint of
an interval of existence, then the interval extends past that endpoint. -/
theorem exists_gt_mem_inwardSemiflowInterval_of_mapClusterPt
    {X : (x : M) → TangentSpace I x} {x y : M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hXin : ∀ z, X z ∈ strictInwardTangentCone I z)
    (hb : 0 < b) (hsub : Ico 0 b ⊆ inwardSemiflowInterval X x)
    (hy : MapClusterPt y (𝓝[<] b) fun t ↦ inwardSemiflow X t x) :
    ∃ c > b, Ico 0 c ⊆ inwardSemiflowInterval X x := by
  obtain ⟨U, hU, τ, hτ, hloc⟩ :=
    exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ico hX hXin y
  have hmem : Ioo (max 0 (b - τ / 2)) b ∈ 𝓝[<] b :=
    Ioo_mem_nhdsLT (max_lt hb (sub_lt_self _ (half_pos hτ)))
  obtain ⟨t₁, ht₁U, ht₁⟩ :=
    ((mapClusterPt_iff_frequently.mp hy U hU).and_eventually hmem).exists
  have ht₁0 : 0 ≤ t₁ := (le_max_left _ _).trans ht₁.1.le
  have ht₁b : t₁ < b := ht₁.2
  have ht₁τ : b - τ / 2 < t₁ := (le_max_right _ _).trans_lt ht₁.1
  have ht₁mem : t₁ ∈ inwardSemiflowInterval X x := hsub ⟨ht₁0, ht₁b⟩
  obtain ⟨γ, hγ0, hγ, _⟩ := hloc _ ht₁U
  have hγ0' : γ 0 = inwardSemiflow X t₁ x := hγ0
  let ε' := (b - t₁ + τ) / 2
  have hε'0 : 0 < ε' := div_pos (by linarith) (by norm_num)
  have hε'τ : ε' < τ := by
    change (b - t₁ + τ) / 2 < τ
    linarith
  have hbε : b < t₁ + ε' := by
    change b < t₁ + (b - t₁ + τ) / 2
    linarith
  obtain ⟨b', hb', hsub'⟩ := exists_Ico_subset_of_mem_inwardSemiflowInterval ht₁mem
  have hb'0 : 0 < b' := ht₁0.trans_lt hb'
  have hcurve := isMIntegralCurveOn_inwardSemiflow hX hsub' hb'0
  obtain ⟨η, hη0, hη, -, -⟩ :=
    IsMIntegralCurveOn.glue_forward ⟨ht₁0, hb'⟩ hε'0 hε'τ hcurve hγ0' hγ
  have hη0' : η 0 = x :=
    hη0.trans (inwardSemiflow_zero _ _ (hsub ⟨le_rfl, hb⟩))
  exact ⟨t₁ + ε', hbε, Ico_subset_inwardSemiflowInterval (by linarith) hη0' hη⟩

omit [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] in
/-- If `b` is the least upper bound of a maximal forward interval, then every time in `[0, b)`
belongs to the interval. -/
theorem Ico_subset_inwardSemiflowInterval_of_isLUB
    {X : (x : M) → TangentSpace I x} {x : M} {b : ℝ}
    (hb : IsLUB (inwardSemiflowInterval X x) b) :
    Ico 0 b ⊆ inwardSemiflowInterval X x := by
  intro t ht
  have hnot : ¬ ∀ u ∈ inwardSemiflowInterval X x, u ≤ t := fun hup ↦
    (not_le.2 ht.2) (hb.2 hup)
  push Not at hnot
  obtain ⟨u, hu, htu⟩ := hnot
  exact mem_inwardSemiflowInterval_of_le hu ht.1 htu.le

omit [T2Space M] in
/-- A least upper bound of a maximal forward interval of a strictly inward `C^∞` field is
strictly positive. -/
theorem pos_of_isLUB_inwardSemiflowInterval
    {X : (x : M) → TangentSpace I x} {x : M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hXin : ∀ z, X z ∈ strictInwardTangentCone I z)
    (hb : IsLUB (inwardSemiflowInterval X x) b) : 0 < b := by
  obtain ⟨c, hc, hsub⟩ :=
    exists_Ico_subset_of_mem_inwardSemiflowInterval (zero_mem_inwardSemiflowInterval hX hXin x)
  exact (half_pos hc).trans_le (hb.1 (hsub ⟨(half_pos hc).le, half_lt_self hc⟩))

/-- A finite right endpoint of a bounded maximal forward interval is not a cluster point of the
semiflow. -/
theorem not_mapClusterPt_nhdsLT_inwardSemiflow
    {X : (x : M) → TangentSpace I x} {x y : M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hXin : ∀ z, X z ∈ strictInwardTangentCone I z)
    (hb : IsLUB (inwardSemiflowInterval X x) b) :
    ¬ MapClusterPt y (𝓝[<] b) fun t ↦ inwardSemiflow X t x := by
  have hb0 := pos_of_isLUB_inwardSemiflowInterval hX hXin hb
  have hsub := Ico_subset_inwardSemiflowInterval_of_isLUB hb
  intro hy
  obtain ⟨c, hc, hsubc⟩ :=
    exists_gt_mem_inwardSemiflowInterval_of_mapClusterPt hX hXin hb0 hsub hy
  have hmid : (b + c) / 2 ∈ Ico 0 c := ⟨by linarith, by linarith⟩
  exact (not_le.2 (by linarith : b < (b + c) / 2)) (hb.1 (hsubc hmid))

/-- **The forward escape lemma.** If the maximal forward interval is bounded above, the semiflow
leaves every compact set as time approaches the least upper bound. -/
theorem eventually_notMem_nhdsLT_inwardSemiflow
    {X : (x : M) → TangentSpace I x} {x : M} {b : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hXin : ∀ z, X z ∈ strictInwardTangentCone I z)
    (hb : IsLUB (inwardSemiflowInterval X x) b) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[<] b, inwardSemiflow X t x ∉ K := by
  by_contra h
  rw [not_eventually] at h
  simp only [not_not] at h
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently h
  exact not_mapClusterPt_nhdsLT_inwardSemiflow hX hXin hb hz

omit [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] in
/-- If the maximal forward interval is unbounded above, it is the whole half-line `[0, ∞)`. -/
theorem inwardSemiflowInterval_eq_Ici_of_not_bddAbove
    {X : (x : M) → TangentSpace I x} {x : M}
    (hub : ¬ BddAbove (inwardSemiflowInterval X x)) :
    inwardSemiflowInterval X x = Ici 0 := by
  refine subset_antisymm (fun t ht ↦ nonneg_of_mem_inwardSemiflowInterval ht) fun t ht ↦ ?_
  obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp hub t
  exact mem_inwardSemiflowInterval_of_le hu ht htu.le

/-- **Global forward existence under a bounded exhaustion speed.** If a proper real function
changes at uniformly bounded speed along a strictly inward `C^∞` field, every forward trajectory
is defined for all nonnegative times. -/
theorem inwardSemiflowInterval_eq_Ici_of_abs_mvfderiv_le
    {X : (x : M) → TangentSpace I x} {f : M → ℝ} {C : ℝ}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hXin : ∀ z, X z ∈ strictInwardTangentCone I z)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hC : ∀ z, |mvfderiv I f z (X z)| ≤ C) (x : M) :
    inwardSemiflowInterval X x = Ici 0 := by
  by_cases hub : BddAbove (inwardSemiflowInterval X x)
  · let b := sSup (inwardSemiflowInterval X x)
    have h0 := zero_mem_inwardSemiflowInterval hX hXin x
    have hne : (inwardSemiflowInterval X x).Nonempty := ⟨0, h0⟩
    have hb : IsLUB (inwardSemiflowInterval X x) b := isLUB_csSup hne hub
    have hb0 := pos_of_isLUB_inwardSemiflowInterval hX hXin hb
    have hsub := Ico_subset_inwardSemiflowInterval_of_isLUB hb
    have hcurve := isMIntegralCurveOn_inwardSemiflow hX hsub hb0
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    let K := f ⁻¹' Icc (f x - C * b) (f x + C * b)
    have hK : IsCompact K := hp.isCompact_preimage isCompact_Icc
    have hmaps : MapsTo (fun t ↦ inwardSemiflow X t x) (Ico 0 b) K := by
      intro t ht
      have hdiff : ∀ u ∈ Ico 0 b, MDifferentiableAt I 𝓘(ℝ) f (inwardSemiflow X u x) :=
        fun u _ ↦ hf.mdifferentiableAt (by simp)
      have hbound : ∀ u ∈ Ico 0 b,
          |mvfderiv I f (inwardSemiflow X u x) (X (inwardSemiflow X u x))| ≤ C :=
        fun u _ ↦ hC _
      have hle := hcurve.abs_sub_le_mul_of_abs_mvfderiv_le isPreconnected_Ico.convex
        hdiff hbound ⟨le_rfl, hb0⟩ ht
      have hx0 : inwardSemiflow X 0 x = x := inwardSemiflow_zero _ _ h0
      have : |f (inwardSemiflow X t x) - f x| ≤ C * b := by
        have := hle
        rw [hx0] at this
        refine this.trans ?_
        have : |t - 0| ≤ b := by
          rw [sub_zero, abs_of_nonneg ht.1]
          exact ht.2.le
        exact mul_le_mul_of_nonneg_left this hC0
      exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
    have hfreq : ∃ᶠ t in 𝓝[<] b, inwardSemiflow X t x ∈ K := by
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsLT hb0] with t ht
      exact hmaps ⟨ht.1.le, ht.2⟩
    obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently hfreq
    exact (not_mapClusterPt_nhdsLT_inwardSemiflow hX hXin hb hz).elim
  · exact inwardSemiflowInterval_eq_Ici_of_not_bddAbove hub

/-! ### Joint smoothness of a globally defined semiflow -/

/-- Restart a globally defined inward semiflow at a time `s` where it is jointly smooth.
If `u` is later than `s` by less than the local existence time `τ` around `ψ(s, x)`,
joint smoothness carries over to time `u`. -/
private theorem contMDiffWithinAt_inwardSemiflow_of_restart
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hglob : ∀ z, Ici 0 ⊆ inwardSemiflowInterval X z)
    {s u : ℝ} {x : M} {U : Set M} {τ : ℝ}
    (hs : 0 ≤ s) (hsu : s < u) (huτ : u - s < τ)
    (hU : U ∈ 𝓝 (inwardSemiflow X s x))
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ inwardSemiflow X p.1 p.2) (Icc 0 τ ×ˢ U))
    (hss : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ inwardSemiflow X p.1 p.2) (Ici 0 ×ˢ univ) (s, x)) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ inwardSemiflow X p.1 p.2) (Ici 0 ×ˢ univ) (u, x) := by
  let J := 𝓘(ℝ, ℝ).prod I
  let D : Set (ℝ × M) := Ici 0 ×ˢ univ
  let B : Set (ℝ × M) := Icc 0 τ ×ˢ U
  let ψ : ℝ × M → M := fun p ↦ inwardSemiflow X p.1 p.2
  let φ : ℝ × M → ℝ × M := fun p ↦ (p.1 - s, ψ (s, p.2))
  have hslice : ContMDiffAt I I ∞ (fun y : M ↦ ψ (s, y)) x := by
    rw [← contMDiffWithinAt_univ]
    have hj : ContMDiff I J ∞ (fun y : M ↦ (s, y)) := contMDiff_const.prodMk contMDiff_id
    exact hss.comp x (hj x).contMDiffWithinAt (fun y _ ↦ ⟨hs, mem_univ _⟩)
  have htime : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M ↦ p.1 - s) := by
    have h : ContDiff ℝ ∞ (fun v : ℝ ↦ v - s) := contDiff_id.sub contDiff_const
    exact h.contMDiff.comp contMDiff_fst
  have hφc : ContinuousAt φ (u, x) :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      (hslice.continuousAt.comp (f := fun p : ℝ × M ↦ p.2) continuousAt_snd)
  have hφ : ContMDiffWithinAt J J ∞ φ D (u, x) :=
    (htime (u, x)).contMDiffWithinAt.prodMk
      ((hslice.comp (u, x) contMDiffAt_snd).contMDiffWithinAt)
  have hφu : φ (u, x) ∈ B :=
    ⟨⟨sub_nonneg.2 hsu.le, huτ.le⟩, mem_of_mem_nhds hU⟩
  have hloc : ContMDiffWithinAt J I ∞ ψ B (φ (u, x)) := hsm _ hφu
  have hpre : φ ⁻¹' B ∈ 𝓝[D] (u, x) := by
    have ht : ∀ᶠ p in 𝓝 (u, x), p.1 ∈ Ioo s (s + τ) :=
      continuousAt_fst.eventually (Ioo_mem_nhds hsu (by linarith))
    have hsp : ∀ᶠ p in 𝓝 (u, x), ψ (s, p.2) ∈ U :=
      (continuous_snd.continuousAt.comp hφc).eventually hU
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ht,
      eventually_nhdsWithin_of_eventually_nhds hsp] with p hpT hpU
    exact ⟨⟨sub_nonneg.2 hpT.1.le, by linarith [hpT.2]⟩, hpU⟩
  have hcomp : ContMDiffWithinAt J I ∞ (ψ ∘ φ) (D ∩ φ ⁻¹' B) (u, x) :=
    hloc.comp (u, x) (hφ.mono inter_subset_left) (fun p hp ↦ hp.2)
  have heq {p : ℝ × M} (hp : p ∈ D ∩ φ ⁻¹' B) : ψ p = (ψ ∘ φ) p := by
    have hps : s ≤ p.1 := sub_nonneg.1 hp.2.1.1
    have hadd := inwardSemiflow_add hX (hglob p.2 hs) (hglob (ψ (s, p.2)) (sub_nonneg.2 hps))
    simpa only [ψ, φ, Function.comp_apply, sub_add_cancel] using hadd.2
  have hcw : ContMDiffWithinAt J I ∞ ψ (D ∩ φ ⁻¹' B) (u, x) :=
    hcomp.congr_of_mem (fun p hp ↦ heq hp) ⟨⟨hs.trans hsu.le, mem_univ _⟩, hφu⟩
  exact (contMDiffWithinAt_inter' hpre).1 hcw

/-- **Joint smoothness of a globally defined inward semiflow.** If `X` is a smooth strictly
inward vector field whose forward semiflow exists for all nonnegative times from every point,
then the semiflow is jointly smooth on `[0, ∞) × M`. -/
theorem contMDiffOn_inwardSemiflow_of_forall_Ici
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)))
    (hXin : ∀ z, X z ∈ strictInwardTangentCone I z)
    (hglob : ∀ z, Ici 0 ⊆ inwardSemiflowInterval X z) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ inwardSemiflow X p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ hp
  have ht : 0 ≤ t := hp.1
  let ψ : ℝ × M → M := fun p ↦ inwardSemiflow X p.1 p.2
  let S : Set ℝ := {s | s ∈ Icc 0 t ∧
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞ ψ (Ici 0 ×ˢ univ) (s, x)}
  have h0S : (0 : ℝ) ∈ S := by
    obtain ⟨U, hU, τ, hτ, -, hsm⟩ := exists_contMDiffOn_local_inwardSemiflow hX hXin x
    have hnhds : (Iio τ ×ˢ U : Set (ℝ × M)) ∈ 𝓝 ((0 : ℝ), x) :=
      prod_mem_nhds (Iio_mem_nhds hτ) hU
    have hsub : (Ici 0 ×ˢ univ : Set (ℝ × M)) ∩ (Iio τ ×ˢ U) ⊆ Icc 0 τ ×ˢ U :=
      fun q hq ↦ ⟨⟨hq.1.1, hq.2.1.le⟩, hq.2.2⟩
    exact ⟨⟨le_rfl, ht⟩, (contMDiffWithinAt_inter hnhds).1
      ((hsm (0, x) ⟨⟨le_rfl, hτ.le⟩, mem_of_mem_nhds hU⟩).mono hsub)⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  let s₀ := sSup S
  have hs₀t : s₀ ≤ t := csSup_le hSne fun s hs ↦ hs.1.2
  have hs₀0 : 0 ≤ s₀ := le_csSup_of_le hSbdd h0S h0S.1.1
  have horbit : ContinuousOn (fun v ↦ inwardSemiflow X v x) (Icc 0 t) :=
    (continuousOn_inwardSemiflow hX (b := t + 1) (fun v hv ↦ hglob x hv.1)
      (by linarith)).mono (fun v hv ↦ ⟨hv.1, lt_add_of_le_of_pos hv.2 zero_lt_one⟩)
  have hs₀S : s₀ ∈ S := by
    by_cases hmem : s₀ ∈ S
    · exact hmem
    · obtain ⟨U, hU, τ, hτ, -, hsm⟩ :=
        exists_contMDiffOn_local_inwardSemiflow hX hXin (inwardSemiflow X s₀ x)
      have hnear : ∀ᶠ v in 𝓝[Icc 0 t] s₀, inwardSemiflow X v x ∈ U :=
        (horbit s₀ ⟨hs₀0, hs₀t⟩).eventually hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
      have ha : s₀ - min δ τ < s₀ := sub_lt_self _ (lt_min hδ hτ)
      obtain ⟨s, hsS, has⟩ := exists_lt_of_lt_csSup hSne ha
      have hss₀ : s < s₀ :=
        lt_of_le_of_ne (le_csSup hSbdd hsS) fun h ↦ hmem (h ▸ hsS)
      have hdist : dist s s₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hss₀)]
        linarith [min_le_left δ τ]
      have hsU : inwardSemiflow X s x ∈ U := hball ⟨hdist, hsS.1⟩
      have hgap : s₀ - s < τ := by linarith [min_le_right δ τ]
      exact ⟨⟨hs₀0, hs₀t⟩,
        contMDiffWithinAt_inwardSemiflow_of_restart hX hglob hsS.1.1 hss₀ hgap hsU hsm hsS.2⟩
  have hs₀eq : s₀ = t := by
    refine le_antisymm hs₀t (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨U, hU, τ, hτ, -, hsm⟩ :=
      exists_contMDiffOn_local_inwardSemiflow hX hXin (inwardSemiflow X s₀ x)
    let u := min t (s₀ + τ / 2)
    have hsu : s₀ < u := lt_min hlt (lt_add_of_pos_right _ (half_pos hτ))
    have huτ : u - s₀ < τ :=
      (sub_le_sub_right (min_le_right _ _) _).trans_lt (half_lt_self hτ)
    have huS : u ∈ S :=
      ⟨⟨hs₀0.trans hsu.le, min_le_left _ _⟩,
        contMDiffWithinAt_inwardSemiflow_of_restart hX hglob hs₀0 hsu huτ hU hsm hs₀S.2⟩
    exact not_lt_of_ge (le_csSup hSbdd huS) hsu
  exact hs₀eq ▸ hs₀S.2

/-! ### The smooth inward deformation -/

omit [CompleteSpace E] in
/-- **Smooth inward deformation.** On a Hausdorff σ-compact smooth manifold modelled on a
finite-dimensional space, with boundary or corners allowed, there is a smooth map `r : M → M`
with values in the intrinsic interior, and a smooth homotopy `Φ : ℝ × M → M` from `r` at time
`0` to the identity at time `1`, such that every `Φ(t, ·)` preserves the intrinsic interior.
For a globally defined inward semiflow `ψ`, these maps are `r x = ψ(1, x)` and
`Φ(t, x) = ψ((1 - t)², x)`; the square makes the flow time nonnegative and smooth for all real
homotopy parameters `t`. -/
theorem exists_smooth_inward_deformation [FiniteDimensional ℝ E] [SigmaCompactSpace M] :
    ∃ (r : M → M) (Φ : ℝ × M → M), ContMDiff I I ∞ r ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ ∧ (∀ x, r x ∈ I.interior M) ∧
      (∀ x, Φ (0, x) = r x) ∧ (∀ x, Φ (1, x) = x) ∧
      ∀ t x, x ∈ I.interior M → Φ (t, x) ∈ I.interior M := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, X, hp, -, hXin, hC⟩ :=
    exists_isProperMap_mem_strictInwardTangentCone_abs_mvfderiv_le (I := I) (M := M)
      (ε := 1 / 2) (by norm_num)
  have hX : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)) := X.contMDiff
  have hglob : ∀ z, Ici 0 ⊆ inwardSemiflowInterval X z := by
    intro z
    rw [inwardSemiflowInterval_eq_Ici_of_abs_mvfderiv_le hX hXin f.contMDiff hp hC z]
  have hsm := contMDiffOn_inwardSemiflow_of_forall_Ici hX hXin hglob
  let r : M → M := fun x ↦ inwardSemiflow X 1 x
  let Φ : ℝ × M → M := fun p ↦ inwardSemiflow X ((1 - p.1) ^ 2) p.2
  have hr : ContMDiff I I ∞ r := by
    have hj : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M ↦ ((1 : ℝ), x)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.1
      (hsm.comp hj.contMDiffOn (fun x _ ↦ ⟨zero_le_one, mem_univ _⟩))
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ := by
    have hq : ContDiff ℝ ∞ (fun v : ℝ ↦ (1 - v) ^ 2) :=
      (contDiff_const.sub contDiff_id).pow 2
    have hj : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M ↦ ((1 - p.1) ^ 2, p.2)) :=
      (hq.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact contMDiffOn_univ.1
      (hsm.comp hj.contMDiffOn (fun p _ ↦ ⟨sq_nonneg _, mem_univ _⟩))
  refine ⟨r, Φ, hr, hΦ, ?_, ?_, ?_, ?_⟩
  · intro x
    exact inwardSemiflow_mem_interior hX hXin (hglob x zero_le_one) zero_lt_one
  · intro x
    norm_num [Φ, r]
  · intro x
    have h : ((1 : ℝ) - 1) ^ 2 = 0 := by norm_num
    change inwardSemiflow X ((1 - 1) ^ 2) x = x
    rw [h]
    exact inwardSemiflow_zero _ _ (hglob x (mem_Ici.2 le_rfl))
  · intro t x hx
    exact inwardSemiflow_mem_interior_of_mem_interior hX hXin hx (hglob x (sq_nonneg _))

end TauCeti
