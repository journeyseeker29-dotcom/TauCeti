/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import Mathlib.Analysis.Convex.Hull

/-!
# Sectorial operators on complex Banach and Hilbert spaces

This file introduces open and closed sectors in `ℂ` and sectorial operators on complex Banach
and Hilbert spaces:

* `TauCeti.openSector`, `TauCeti.closedSector`: the open sector
  `{z : ℂ | z ≠ 0 ∧ |z.arg| < μ}` and closed sector `{z : ℂ | z = 0 ∨ |z.arg| ≤ ω}`.
* `TauCeti.IsSectorial`: a partial linear map `T : E →ₗ.[ℂ] E` is sectorial of type `ω ∈ [0, π)`
  if for every `θ ∈ (ω, π)`, every `z ∉ closedSector θ` lies in `T.continuousResolventSet`
  and satisfies the uniform resolvent bound `‖T.resolvent z‖ ≤ C / ‖z‖`.
* `TauCeti.IsSectorial.spectrum_subset`: `T.spectrum ⊆ closedSector ω`.
* `TauCeti.IsSectorial.isClosed`: every sectorial operator is closed.
* `TauCeti.IsSectorial.adjoint`: on a complex Hilbert space, the adjoint of a densely defined
  sectorial operator of type `ω` is sectorial of type `ω`, with
  `(T.adjoint).resolvent (starRingEnd ℂ z) = (T.resolvent z).adjoint`.
* `TauCeti.IsSectorial.dense_range`: an injective sectorial operator on a complex Hilbert space
  has dense range.
* `TauCeti.IsSectorial.of_isSelfAdjoint_nonneg`: every nonnegative self-adjoint operator on a
  complex Hilbert space is sectorial of type `0`.

## References

* A. McIntosh, *Operators which have an `H_∞` functional calculus*, in Miniconference on
  Operator Theory and Partial Differential Equations (North Ryde, 1986), Proc. Centre Math.
  Anal. Austral. Nat. Univ. **14**, ANU, Canberra (1986), 210–231.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Operator Theory: Advances and
  Applications **169**, Birkhäuser, Basel (2006), Chapter 2.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped InnerProductSpace Real

namespace TauCeti

/-! ### Open and closed sectors in `ℂ` -/

/-- The open sector of half-angle `μ` around the positive real axis:
`{z : ℂ | z ≠ 0 ∧ |z.arg| < μ}`. -/
def openSector (μ : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ |z.arg| < μ}

/-- The closed sector of half-angle `ω` around the positive real axis:
`{z : ℂ | z = 0 ∨ |z.arg| ≤ ω}`. -/
def closedSector (ω : ℝ) : Set ℂ :=
  {z : ℂ | z = 0 ∨ |z.arg| ≤ ω}

/-- Membership characterization for `openSector`. -/
@[simp]
theorem mem_openSector {μ : ℝ} {z : ℂ} : z ∈ openSector μ ↔ z ≠ 0 ∧ |z.arg| < μ :=
  Iff.rfl

/-- Membership characterization for `closedSector`. -/
@[simp]
theorem mem_closedSector {ω : ℝ} {z : ℂ} : z ∈ closedSector ω ↔ z = 0 ∨ |z.arg| ≤ ω :=
  Iff.rfl

/-- Zero belongs to every closed sector. -/
theorem zero_mem_closedSector (ω : ℝ) : (0 : ℂ) ∈ closedSector ω :=
  Or.inl rfl

/-- Zero does not belong to any open sector. -/
theorem zero_notMem_openSector (μ : ℝ) : (0 : ℂ) ∉ openSector μ :=
  fun h ↦ h.1 rfl

/-- Every open sector is contained in the closed sector of the same angle. -/
theorem openSector_subset_closedSector {μ : ℝ} : openSector μ ⊆ closedSector μ :=
  fun _ hz ↦ Or.inr hz.2.le

/-- `openSector` is monotone in its half-angle. -/
theorem openSector_mono {μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) : openSector μ₁ ⊆ openSector μ₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans_le h⟩

/-- `closedSector` is monotone in its half-angle. -/
theorem closedSector_mono {ω₁ ω₂ : ℝ} (h : ω₁ ≤ ω₂) : closedSector ω₁ ⊆ closedSector ω₂ :=
  fun _ hz ↦ hz.imp_right fun harg ↦ harg.trans h

/-- Every positive real number lies in `openSector μ` for `μ > 0`. -/
theorem ofReal_pos_mem_openSector {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    (t : ℂ) ∈ openSector μ := by
  refine ⟨Complex.ofReal_ne_zero.mpr ht.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
  exact hμ

/-- Every negative real number lies outside `closedSector θ` for `θ < π`. -/
theorem neg_ofReal_pos_notMem_closedSector {t θ : ℝ} (ht : 0 < t) (hθ : θ < π) :
    (-(t : ℂ)) ∉ closedSector θ := by
  rw [mem_closedSector, not_or]
  refine ⟨neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne'), ?_⟩
  have harg : (-(t : ℂ)).arg = π := by
    rw [← Complex.ofReal_neg]
    exact Complex.arg_ofReal_of_neg (neg_lt_zero.mpr ht)
  rw [harg, abs_of_pos Real.pi_pos]
  exact not_le.mpr hθ

/-- The argument of `exp (u + θ * I)` is `θ` for `θ ∈ (-π, π]`. -/
theorem arg_exp_add_mul_I {u θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) :
    (Complex.exp ((u : ℂ) + (θ : ℂ) * I)).arg = θ := by
  rw [Complex.exp_add, mul_comm (Complex.exp (u : ℂ)),
    ← Complex.ofReal_exp, Complex.arg_mul_ofReal _ (Real.exp_pos u),
    Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨h1, by linarith⟩

/-- `exp (u + θ * I)` lies in `openSector μ` whenever `|θ| < μ ≤ π`. -/
theorem exp_mem_openSector {u θ μ : ℝ} (hθ : |θ| < μ) (hμ : μ ≤ π) :
    Complex.exp ((u : ℂ) + (θ : ℂ) * I) ∈ openSector μ := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [arg_exp_add_mul_I (by linarith [(abs_lt.mp hθ).1]) (by linarith [(abs_lt.mp hθ).2])]
  exact hθ

/-- `exp (u + θ * I)` lies outside `closedSector ω` whenever `ω < |θ| ≤ π`. -/
theorem exp_notMem_closedSector {u θ ω : ℝ} (hω : ω < |θ|) (hθ : |θ| ≤ π) :
    Complex.exp ((u : ℂ) + (θ : ℂ) * I) ∉ closedSector ω := by
  rw [mem_closedSector, not_or]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  by_cases hneg : θ = -π
  · subst hneg
    have harg : (Complex.exp ((u : ℂ) + ((-π : ℝ) : ℂ) * I)).arg = π := by
      rw [Complex.exp_add, mul_comm (Complex.exp (u : ℂ)), ← Complex.ofReal_exp,
        Complex.arg_mul_ofReal _ (Real.exp_pos u)]
      have : Complex.exp (((-π : ℝ) : ℂ) * I) = (-1 : ℂ) := by
        rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [this, Complex.arg_neg_one]
    rw [harg, abs_of_pos Real.pi_pos]
    rw [abs_neg, abs_of_pos Real.pi_pos] at hω
    exact not_le.mpr hω
  · rw [arg_exp_add_mul_I (lt_of_le_of_ne (abs_le.mp hθ).1 (Ne.symm hneg)) (abs_le.mp hθ).2]
    exact not_le.mpr hω

/-- Complex conjugation preserves `|z.arg|`. -/
theorem abs_arg_conj (z : ℂ) : |(starRingEnd ℂ z).arg| = |z.arg| := by
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · exact abs_neg z.arg

/-- `openSector μ` is closed under complex conjugation. -/
theorem conj_mem_openSector {μ : ℝ} {z : ℂ} (hz : z ∈ openSector μ) :
    starRingEnd ℂ z ∈ openSector μ :=
  ⟨(map_ne_zero (starRingEnd ℂ)).mpr hz.1, by rw [abs_arg_conj]; exact hz.2⟩

/-- The complement of `closedSector ω` is closed under complex conjugation. -/
theorem conj_notMem_closedSector {ω : ℝ} {z : ℂ} (hz : z ∉ closedSector ω) :
    starRingEnd ℂ z ∉ closedSector ω := by
  rw [mem_closedSector, not_or] at hz ⊢
  exact ⟨(map_ne_zero (starRingEnd ℂ)).mpr hz.1, by rw [abs_arg_conj]; exact hz.2⟩

/-- Scaling by a positive real preserves `openSector μ`. -/
theorem pos_mul_mem_openSector {μ t : ℝ} {z : ℂ} (ht : 0 < t) (hz : z ∈ openSector μ) :
    (t : ℂ) * z ∈ openSector μ := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hz.1, ?_⟩
  rw [mul_comm, Complex.arg_mul_ofReal z ht]
  exact hz.2

/-- `openSector μ` is open in `ℂ` for `μ ≤ π`. -/
theorem isOpen_openSector {μ : ℝ} (hμ : μ ≤ π) : IsOpen (openSector μ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hnotneg : z ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    have hre : z.re < 0 := lt_of_le_of_ne h.1 (fun h0 ↦ hz.1 (Complex.ext h0 h.2))
    have harg : z.arg = π := Complex.arg_eq_pi_iff.mpr ⟨hre, h.2⟩
    have : |z.arg| = π := by rw [harg, abs_of_pos Real.pi_pos]
    linarith [hz.2]
  have hcont : ContinuousAt (fun w : ℂ ↦ |w.arg|) z :=
    continuous_abs.continuousAt.comp (Complex.continuousAt_arg hnotneg)
  have h1 : {w : ℂ | w ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz.1
  have h2 : {w : ℂ | |w.arg| < μ} ∈ 𝓝 z := hcont.eventually (gt_mem_nhds hz.2)
  exact Filter.inter_mem h1 h2

/-! ### Sectorial operators -/

/-- A partial linear map `T : E →ₗ.[ℂ] E` on a complex normed space is **sectorial of type `ω`**
(`0 ≤ ω < π`) if for every `θ ∈ (ω, π)`, the complement of `closedSector θ` is contained in
`T.continuousResolventSet` and the resolvent satisfies the uniform bound
`‖T.resolvent z‖ ≤ C / ‖z‖`. -/
def IsSectorial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (ω : ℝ) : Prop :=
  0 ≤ ω ∧ ω < π ∧
    ∀ θ, ω < θ → θ < π →
      (∀ z, z ∉ closedSector θ → z ∈ T.continuousResolventSet) ∧
      ∃ C > 0, ∀ z, z ∉ closedSector θ → ‖T.resolvent z‖ ≤ C / ‖z‖

namespace IsSectorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →ₗ.[ℂ] E} {ω : ℝ}

/-- The sectoriality angle is nonnegative. -/
theorem nonneg (hT : IsSectorial T ω) : 0 ≤ ω := hT.1

/-- The sectoriality angle is strictly less than `π`. -/
theorem lt_pi (hT : IsSectorial T ω) : ω < π := hT.2.1

/-- Every point outside `closedSector θ` (`ω < θ < π`) lies in `T.continuousResolventSet`. -/
theorem mem_continuousResolventSet_of_notMem_closedSector (hT : IsSectorial T ω)
    {θ : ℝ} (hωθ : ω < θ) (hθπ : θ < π) {z : ℂ} (hz : z ∉ closedSector θ) :
    z ∈ T.continuousResolventSet :=
  (hT.2.2 θ hωθ hθπ).1 z hz

/-- Uniform resolvent bound `‖T.resolvent z‖ ≤ C / ‖z‖` outside `closedSector θ`. -/
theorem exists_norm_resolvent_le (hT : IsSectorial T ω) {θ : ℝ} (hωθ : ω < θ) (hθπ : θ < π) :
    ∃ C > 0, ∀ z, z ∉ closedSector θ → ‖T.resolvent z‖ ≤ C / ‖z‖ :=
  (hT.2.2 θ hωθ hθπ).2

/-- Every point outside `closedSector ω` belongs to `T.continuousResolventSet`. -/
theorem mem_continuousResolventSet (hT : IsSectorial T ω) {z : ℂ} (hz : z ∉ closedSector ω) :
    z ∈ T.continuousResolventSet := by
  rw [mem_closedSector, not_or, not_le] at hz
  by_cases hpi : |z.arg| < π
  · refine hT.mem_continuousResolventSet_of_notMem_closedSector
      (θ := (ω + |z.arg|) / 2) (by linarith [hz.2]) (by linarith [hz.2, hpi]) ?_
    rw [mem_closedSector, not_or, not_le]
    exact ⟨hz.1, by linarith [hz.2]⟩
  · refine hT.mem_continuousResolventSet_of_notMem_closedSector
      (θ := (ω + π) / 2) (by linarith [hT.lt_pi]) (by linarith [hT.lt_pi]) ?_
    rw [mem_closedSector, not_or, not_le]
    exact ⟨hz.1, by linarith [hT.lt_pi, not_lt.mp hpi]⟩

/-- The spectrum of a sectorial operator of type `ω` is contained in `closedSector ω`. -/
theorem spectrum_subset (hT : IsSectorial T ω) : T.spectrum ⊆ closedSector ω := by
  intro z hz
  by_contra hnot
  exact (T.mem_spectrum_iff z).mp hz (hT.mem_continuousResolventSet hnot)

/-- Increasing the sectoriality angle preserves sectoriality. -/
theorem mono (hT : IsSectorial T ω) {ω' : ℝ} (hω : ω ≤ ω') (hω' : ω' < π) :
    IsSectorial T ω' :=
  ⟨hT.nonneg.trans hω, hω', fun θ hθ hθπ ↦ hT.2.2 θ (hω.trans_lt hθ) hθπ⟩

/-- Every negative real number lies in the resolvent set of a sectorial operator. -/
theorem neg_ofReal_mem_continuousResolventSet (hT : IsSectorial T ω) {t : ℝ} (ht : 0 < t) :
    (-(t : ℂ)) ∈ T.continuousResolventSet :=
  hT.mem_continuousResolventSet (neg_ofReal_pos_notMem_closedSector ht hT.lt_pi)

/-- Every sectorial operator on a complex normed space is closed. -/
theorem isClosed (hT : IsSectorial T ω) : T.IsClosed :=
  LinearPMap.isClosed_of_mem_continuousResolventSet
    (hT.neg_ofReal_mem_continuousResolventSet zero_lt_one)

/-- Uniform bound on `(-t) • T.resolvent (-t)` along the negative real axis. -/
theorem exists_neg_real_resolvent_bound (hT : IsSectorial T ω) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → ‖(-(t : ℂ)) • T.resolvent (-(t : ℂ))‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hT.exists_norm_resolvent_le
    (θ := (ω + π) / 2) (by linarith [hT.lt_pi]) (by linarith [hT.lt_pi])
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hnot : (-(t : ℂ)) ∉ closedSector ((ω + π) / 2) :=
    neg_ofReal_pos_notMem_closedSector ht (by linarith [hT.lt_pi])
  have hnorm : ‖(-(t : ℂ))‖ = t := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le]
  rw [norm_smul, hnorm]
  calc t * ‖T.resolvent (-(t : ℂ))‖ ≤ t * (C / t) := by
        have h := hbound (-(t : ℂ)) hnot
        rw [hnorm] at h
        exact mul_le_mul_of_nonneg_left h ht.le
    _ = C := mul_div_cancel₀ C ht.ne'

/-! ### Adjoint, dense range, and nonnegative self-adjoint operators on Hilbert spaces -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T` is densely defined and `z ∈ T.continuousResolventSet`, then `starRingEnd ℂ z`
lies in `T.adjoint.continuousResolventSet` with resolvent `(T.resolvent z).adjoint`. -/
private theorem isResolventAt_adjoint {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    {z : ℂ} (hz : z ∈ T.continuousResolventSet) :
    T.adjoint.IsResolventAt (starRingEnd ℂ z) (T.resolvent z).adjoint := by
  set R : H →L[ℂ] H := T.resolvent z
  have hR : T.IsResolventAt z R := LinearPMap.isResolventAt_resolvent hz
  have hpair (y : H) (u : T.domain) :
      ⟪(starRingEnd ℂ z) • R.adjoint y - y, (u : H)⟫_ℂ = ⟪R.adjoint y, T u⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hu : R (z • (u : H) - T u) = (u : H) := hR.apply_smul_sub u
    have hRu : R (T u) = z • R (u : H) - (u : H) := by
      rw [map_sub, map_smul] at hu
      exact (sub_eq_of_eq_add' (eq_add_of_sub_eq hu)).symm
    rw [hRu, inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
      RCLike.conj_conj, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨fun y ↦ LinearPMap.mem_adjoint_domain_of_exists (R.adjoint y)
      ⟨(starRingEnd ℂ z) • R.adjoint y - y, hpair y⟩, fun y ↦ ?_, fun v ↦ ?_⟩
  · have hval : T.adjoint ⟨R.adjoint y, LinearPMap.mem_adjoint_domain_of_exists (R.adjoint y)
        ⟨(starRingEnd ℂ z) • R.adjoint y - y, hpair y⟩⟩ =
        (starRingEnd ℂ z) • R.adjoint y - y :=
      LinearPMap.adjoint_apply_eq hd _ (hpair y)
    rw [hval, sub_sub_cancel]
  · apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hRx : R x ∈ T.domain := hR.mem_domain x
    have hadj : ⟪T ⟨R x, hRx⟩, (v : H)⟫_ℂ = ⟪R x, T.adjoint v⟫_ℂ := by
      have h := LinearPMap.adjoint_isFormalAdjoint hd v ⟨R x, hRx⟩
      have h' := congrArg (starRingEnd ℂ) h
      simpa only [inner_conj_symm] using h'.symm
    calc ⟪R x, (starRingEnd ℂ z) • (v : H) - T.adjoint v⟫_ℂ
        = (starRingEnd ℂ z) * ⟪R x, (v : H)⟫_ℂ - ⟪R x, T.adjoint v⟫_ℂ := by
          rw [inner_sub_right, inner_smul_right]
      _ = ⟪z • R x - T ⟨R x, hRx⟩, (v : H)⟫_ℂ := by
          rw [← hadj, inner_sub_left, inner_smul_left]
      _ = ⟪x, (v : H)⟫_ℂ := by rw [hR.smul_sub_apply x]

/-- For a densely defined sectorial operator `T` on a complex Hilbert space, the resolvent of
`T.adjoint` at `starRingEnd ℂ z` is `(T.resolvent z).adjoint` for `z ∉ closedSector ω`. -/
theorem adjoint_resolvent_eq {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hT : IsSectorial T ω) {z : ℂ} (hz : z ∉ closedSector ω) :
    T.adjoint.resolvent (starRingEnd ℂ z) = (T.resolvent z).adjoint :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_adjoint hd (hT.mem_continuousResolventSet hz))

/-- The adjoint of a densely defined sectorial operator of type `ω` on a complex Hilbert space
is sectorial of type `ω`. -/
theorem adjoint {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) (hT : IsSectorial T ω) :
    IsSectorial T.adjoint ω := by
  refine ⟨hT.nonneg, hT.lt_pi, fun θ hωθ hθπ ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := hT.exists_norm_resolvent_le hωθ hθπ
  refine ⟨fun z hz ↦ ?_, C, hC, fun z hz ↦ ?_⟩
  · have hzc : starRingEnd ℂ z ∈ T.continuousResolventSet :=
      hT.mem_continuousResolventSet_of_notMem_closedSector hωθ hθπ (conj_notMem_closedSector hz)
    have hres := isResolventAt_adjoint hd hzc
    rw [RCLike.conj_conj] at hres
    exact hres.mem_continuousResolventSet
  · have hzc : starRingEnd ℂ z ∉ closedSector ω :=
      fun h ↦ conj_notMem_closedSector hz (closedSector_mono hωθ.le h)
    have heq : T.adjoint.resolvent z = (T.resolvent (starRingEnd ℂ z)).adjoint := by
      have := hT.adjoint_resolvent_eq hd hzc
      rwa [RCLike.conj_conj] at this
    rw [heq, LinearIsometryEquiv.norm_map]
    simpa only [Complex.norm_conj] using hbound (starRingEnd ℂ z) (conj_notMem_closedSector hz)

omit [CompleteSpace H] in
/-- Minimal-norm elements of a decreasing sequence of nonempty closed convex sets with bounded
norms form a Cauchy sequence. -/
private theorem cauchySeq_of_minimal_norm_nested {K : ℕ → Set H} {v : ℕ → H} {B : ℝ}
    (hK_conv : ∀ m, Convex ℝ (K m)) (hK_anti : ∀ {m k}, m ≤ k → K k ⊆ K m)
    (hvK : ∀ m, v m ∈ K m) (hvmin : ∀ m, ‖v m‖ = ⨅ w : K m, ‖(w : H)‖)
    (hv_bdd : ∀ m, ‖v m‖ ≤ B) : CauchySeq v := by
  have hv_mono : Monotone (fun m ↦ ‖v m‖) := fun m k hmk ↦ by
    dsimp only; rw [hvmin m]
    exact ciInf_le (f := fun w : K m ↦ ‖(w : H)‖)
      ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨v k, hK_anti hmk (hvK k)⟩
  have hL := tendsto_atTop_ciSup hv_mono ⟨B, forall_mem_range.mpr hv_bdd⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp (hL.pow 2).cauchySeq) (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  wlog hmk : m ≤ k generalizing m k
  · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hmk)
  have hmid : ((2 : ℝ)⁻¹ • (v m + v k)) ∈ K m := by
    have hconv := hK_conv m (hvK m) (hK_anti hmk (hvK k)) (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [← smul_add] at hconv
  have hmid_ge : ‖v m‖ ≤ ‖(2 : ℝ)⁻¹ • (v m + v k)‖ := by
    rw [hvmin m]
    exact ciInf_le (f := fun w : K m ↦ ‖(w : H)‖)
      ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨_, hmid⟩
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (v k) (v m)
  have h1 : 2 * ‖v m‖ ≤ ‖v k + v m‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hmid_ge
    rw [add_comm (v k) (v m)]; linarith
  have hmid_sq : 4 * ‖v m‖ ^ 2 ≤ ‖v k + v m‖ ^ 2 := by
    nlinarith [norm_nonneg (v m), norm_nonneg (v k + v m)]
  have hdist_sq : |‖v k‖ ^ 2 - ‖v m‖ ^ 2| < ε ^ 2 / 2 := by
    simpa [Real.dist_eq] using hN k hk m hm
  have hlt : ‖v k - v m‖ ^ 2 < ε ^ 2 := by linarith [(abs_lt.mp hdist_sq).2]
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [norm_nonneg (v k - v m)]

/-- Decreasing closed convex hulls of tails of a bounded sequence in a complex Hilbert space have
minimal-norm elements converging in norm. -/
private theorem exists_tendsto_convexHull_tail {w : ℕ → H} {B : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ B) :
    ∃ (w₀ : H) (v : ℕ → H),
      (∀ m, v m ∈ closure (convexHull ℝ {x : H | ∃ n ≥ m, x = w n})) ∧
      Tendsto v atTop (𝓝 w₀) := by
  let S : ℕ → Set H := fun m ↦ {x : H | ∃ n ≥ m, x = w n}
  let K : ℕ → Set H := fun m ↦ closure (convexHull ℝ (S m))
  have hK_ne : ∀ m, (K m).Nonempty := fun m ↦
    ⟨w m, subset_closure (subset_convexHull ℝ (S m) ⟨m, le_rfl, rfl⟩)⟩
  have hK_conv : ∀ m, Convex ℝ (K m) := fun m ↦ (convex_convexHull ℝ (S m)).closure
  have hK_anti : ∀ {m k}, m ≤ k → K k ⊆ K m := fun hmk ↦
    closure_mono (convexHull_mono fun _ ⟨n, hn, hx⟩ ↦ ⟨n, hmk.trans hn, hx⟩)
  have hK_bdd : ∀ m, ∀ x ∈ K m, ‖x‖ ≤ B := fun m x hx ↦
    mem_closedBall_zero_iff.mp (closure_minimal
      (convexHull_min (fun _ hx' ↦ by
        obtain ⟨n, _, rfl⟩ := hx'; exact mem_closedBall_zero_iff.mpr (hw n))
        (convex_closedBall (0 : H) B)) isClosed_closedBall hx)
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  choose v hvK hvmin using fun m ↦
    exists_norm_eq_iInf_of_complete_convex (hK_ne m) isClosed_closure.isComplete (hK_conv m) (0 : H)
  have hvmin' : ∀ m, ‖v m‖ = ⨅ w : K m, ‖(w : H)‖ := fun m ↦ by
    simpa only [zero_sub, norm_neg] using hvmin m
  have hv_cauchy := cauchySeq_of_minimal_norm_nested hK_conv hK_anti hvK hvmin'
    (fun m ↦ hK_bdd m (v m) (hvK m))
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  exact ⟨w₀, v, hvK, hw₀⟩

omit [CompleteSpace H] in
/-- Approximate an element `v` in the closed convex hull of `{w n | n ≥ m}` by a finite convex
combination in `T.domain` preserving the inner product with `y` and the `T`-norm bound. -/
private theorem dense_range_approx {T : H →ₗ.[ℂ] H} {C : ℝ} {y v : H} {t : ℕ → ℝ}
    {w : ℕ → T.domain} {m : ℕ} (ht_pos : ∀ n, 0 < t n)
    (ht_anti : ∀ {n}, m ≤ n → t n ≤ t m) (hw_norm : ∀ n, ‖(w n : H)‖ ≤ C * ‖y‖)
    (hTw : ∀ n, T (w n) = (t n : ℂ) • (y - (w n : H)))
    (hw_inner : ∀ n, ⟪(w n : H), y⟫_ℂ = ⟪y, y⟫_ℂ)
    (hvK : v ∈ closure (convexHull ℝ {x : H | ∃ n ≥ m, x = (w n : H)})) :
    ∃ u : T.domain, ‖(u : H) - v‖ < t m ∧
      ‖T u‖ ≤ t m * (1 + C) * ‖y‖ ∧ ⟪(u : H), y⟫_ℂ = ⟪y, y⟫_ℂ := by
  obtain ⟨x, hx, hxv⟩ := Metric.mem_closure_iff.mp hvK (t m) (ht_pos m)
  rw [convexHull_eq] at hx
  obtain ⟨ι, s, c, z, hc0, hc1, hzS, rfl⟩ := hx
  choose idx hidx_ge hidx_eq using fun i (hi : i ∈ s) ↦ hzS i hi
  let u : T.domain := ∑ i ∈ s.attach, (c i.val : ℂ) • w (idx i.val i.property)
  have hu_coe : (u : H) = s.centerMass c z := by
    rw [s.centerMass_eq_of_sum_1 z hc1]
    simp only [u, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [← Finset.sum_attach s (fun i ↦ c i • z i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hidx_eq i.val i.property, Complex.coe_smul]
  refine ⟨u, by rw [hu_coe, ← dist_eq_norm, dist_comm]; exact hxv, ?_, ?_⟩
  · have hTu : T u = ∑ i ∈ s.attach, (c i.val : ℂ) • T (w (idx i.val i.property)) := by
      dsimp only [u]
      rw [show T (∑ i ∈ s.attach, (c i.val : ℂ) • w (idx i.val i.property)) =
        T.toFun (∑ i ∈ s.attach, (c i.val : ℂ) • w (idx i.val i.property)) from rfl, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ T.map_smul _ _
    rw [hTu]
    calc ‖∑ i ∈ s.attach, (c i.val : ℂ) • T (w (idx i.val i.property))‖
        ≤ ∑ i ∈ s.attach, ‖(c i.val : ℂ) • T (w (idx i.val i.property))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, c i.val * (t m * (1 + C) * ‖y‖) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc0 i.val i.property), hTw,
            norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht_pos _).le]
          have hsub : ‖y - (w (idx i.val i.property) : H)‖ ≤ (1 + C) * ‖y‖ := by
            calc ‖y - (w (idx i.val i.property) : H)‖
                ≤ ‖y‖ + ‖(w (idx i.val i.property) : H)‖ := norm_sub_le _ _
              _ ≤ ‖y‖ + C * ‖y‖ := add_le_add le_rfl (hw_norm _)
              _ = (1 + C) * ‖y‖ := by ring
          rw [mul_assoc (t m) (1 + C) ‖y‖]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (ht_anti (hidx_ge i.val i.property)) hsub (norm_nonneg _) (ht_pos m).le)
            (hc0 i.val i.property)
      _ = t m * (1 + C) * ‖y‖ := by rw [← Finset.sum_mul, Finset.sum_attach s c, hc1, one_mul]
  · dsimp only [u]
    rw [Submodule.coe_sum, sum_inner]
    simp_rw [Submodule.coe_smul_of_tower, inner_smul_left]
    have hconj : ∀ i ∈ s.attach,
        (starRingEnd ℂ) (c i.val : ℂ) * ⟪(w (idx i.val i.property) : H), y⟫_ℂ =
          (c i.val : ℂ) * ⟪y, y⟫_ℂ := fun i _ ↦ by rw [Complex.conj_ofReal, hw_inner]
    rw [Finset.sum_congr rfl hconj, ← Finset.sum_mul, Finset.sum_attach s (fun i ↦ (c i : ℂ))]
    have : (∑ i ∈ s, (c i : ℂ)) = ((∑ i ∈ s, c i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hc1, Complex.ofReal_one, one_mul]

/-- **Dense range of an injective sectorial operator on a Hilbert space.**
If `T` is an injective sectorial operator on a complex Hilbert space `H`, then the range of `T`
is dense in `H`. -/
theorem dense_range {T : H →ₗ.[ℂ] H} (hT : IsSectorial T ω)
    (hinj : Function.Injective T) : Dense (LinearMap.range T.toFun : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  ext y
  simp only [Submodule.mem_bot, Submodule.mem_orthogonal]
  refine ⟨fun hy ↦ ?_, fun h0 _ _ ↦ by simp [h0]⟩
  obtain ⟨C, _, hneg⟩ := hT.exists_neg_real_resolvent_bound
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have hmem : ∀ n, T.resolvent (-(t n : ℂ)) y ∈ T.domain := fun n ↦
    LinearPMap.resolvent_mem_domain (hT.neg_ofReal_mem_continuousResolventSet (ht_pos n)) y
  let w : ℕ → T.domain := fun n ↦ (-(t n : ℂ)) • ⟨T.resolvent (-(t n : ℂ)) y, hmem n⟩
  have hw_norm : ∀ n, ‖(w n : H)‖ ≤ C * ‖y‖ := fun n ↦
    (ContinuousLinearMap.le_opNorm (-(t n : ℂ) • T.resolvent (-(t n : ℂ))) y).trans
      (mul_le_mul_of_nonneg_right (hneg (t n) (ht_pos n)) (norm_nonneg y))
  have hTw : ∀ n, T (w n) = (t n : ℂ) • (y - (w n : H)) := fun n ↦ by
    have hsmul := LinearPMap.smul_sub_apply_resolvent
      (hT.neg_ofReal_mem_continuousResolventSet (ht_pos n)) y
    have hTval : T ⟨T.resolvent (-(t n : ℂ)) y, hmem n⟩ =
        (-(t n : ℂ)) • T.resolvent (-(t n : ℂ)) y - y :=
      (sub_eq_of_eq_add' (eq_add_of_sub_eq hsmul)).symm
    -- Expand `w n = -(t n) • R(-(t n)) y` and apply `T.map_smul`.
    change T ((-(t n : ℂ)) • ⟨T.resolvent (-(t n : ℂ)) y, hmem n⟩) = _
    rw [T.map_smul, hTval, smul_sub]
    -- Rewrite `(-(t n)) • R(-(t n)) y` back as `(w n : H)`.
    change -(t n : ℂ) • (w n : H) - -(t n : ℂ) • y = (t n : ℂ) • (y - (w n : H))
    rw [neg_smul, neg_smul, sub_neg_eq_add, smul_sub, sub_eq_add_neg, add_comm]
  have hw_inner : ∀ n, ⟪(w n : H), y⟫_ℂ = ⟪y, y⟫_ℂ := fun n ↦ by
    have horth : ⟪T (w n), y⟫_ℂ = 0 :=
      hy (T (w n)) (Submodule.le_topologicalClosure (LinearMap.range T.toFun) ⟨w n, rfl⟩)
    rw [hTw n, inner_smul_left, inner_sub_left] at horth
    have htne : (starRingEnd ℂ) (t n : ℂ) ≠ 0 := by simp [(ht_pos n).ne']
    exact (sub_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left htne)).symm
  obtain ⟨w₀, v, hvK, hw₀⟩ := exists_tendsto_convexHull_tail (w := fun n ↦ (w n : H)) hw_norm
  choose u hu_dist hu_T hu_inner using fun m ↦
    dense_range_approx ht_pos (fun hmn ↦ inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hw_norm hTw hw_inner (hvK m)
  have ht_zero : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_tendsto : Tendsto (fun m ↦ (u m : H)) atTop (𝓝 w₀) := by
    simpa using (squeeze_zero_norm (fun m ↦ (hu_dist m).le) ht_zero).add hw₀
  have hTu_tendsto : Tendsto (fun m ↦ T (u m)) atTop (𝓝 0) :=
    squeeze_zero_norm hu_T (by simpa using (ht_zero.mul_const (1 + C)).mul_const ‖y‖)
  have hgraph : (w₀, (0 : H)) ∈ T.graph :=
    hT.isClosed.mem_of_tendsto (hu_tendsto.prodMk_nhds hTu_tendsto)
      (Eventually.of_forall fun m ↦
        (T.mem_graph_iff (x := ((u m : H), T (u m)))).mpr ⟨u m, rfl, rfl⟩)
  obtain ⟨w₀', hw₀'_eq, hw₀'_val⟩ := (T.mem_graph_iff (x := (w₀, 0))).mp hgraph
  dsimp only at hw₀'_eq hw₀'_val
  have hw₀_zero : w₀ = 0 := by
    have : w₀' = 0 := hinj (by rw [hw₀'_val, LinearPMap.map_zero])
    rw [← hw₀'_eq, this]; rfl
  have hconst : ⟪y, y⟫_ℂ = ⟪w₀, y⟫_ℂ :=
    tendsto_nhds_unique (by simpa only [hu_inner] using tendsto_const_nhds)
      (hu_tendsto.inner tendsto_const_nhds)
  rw [hw₀_zero, inner_zero_left] at hconst
  exact inner_self_eq_zero.mp hconst

/-- Lower bound `(sin θ * ‖z‖) * ‖x‖ ≤ ‖z • x - A x‖` for a nonnegative self-adjoint operator
`A` and `z ∉ closedSector θ` (`0 < θ < π`). -/
private theorem selfAdjoint_nonneg_lower_bound {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hnonneg : ∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_ℂ)
    {θ : ℝ} (hθ0 : 0 < θ) {z : ℂ} (hz : z ∉ closedSector θ) (x : A.domain) :
    (Real.sin θ * ‖z‖) * ‖(x : H)‖ ≤ ‖z • (x : H) - A x‖ := by
  rw [mem_closedSector, not_or, not_le] at hz
  have hz_ne : z ≠ 0 := hz.1
  by_cases hre : z.re ≤ 0
  · have hsq : ‖z‖ ^ 2 * ‖(x : H)‖ ^ 2 ≤ ‖z • (x : H) - A x‖ ^ 2 := by
      have hexp : ‖z • (x : H) - A x‖ ^ 2 =
          ‖z • (x : H)‖ ^ 2 - 2 * (⟪z • (x : H), A x⟫_ℂ).re + ‖A x‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) (z • (x : H)) (A x)
      have hre_inner : (⟪z • (x : H), A x⟫_ℂ).re ≤ 0 := by
        have hsym : ⟪(x : H), A x⟫_ℂ = ⟪A x, (x : H)⟫_ℂ := (hA.isFormalAdjoint x x).symm
        have him0 : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
          have hconj := inner_conj_symm (𝕜 := ℂ) (A x) (x : H)
          rw [hsym] at hconj
          exact Complex.conj_eq_iff_im.mp hconj
        rw [inner_smul_left, hsym]
        -- `Complex.re` agrees with `RCLike.re` on `ℂ`.
        change ((starRingEnd ℂ z) * ⟪A x, (x : H)⟫_ℂ).re ≤ 0
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, him0, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hre (hnonneg x)
      have hnorm_smul : ‖z • (x : H)‖ ^ 2 = ‖z‖ ^ 2 * ‖(x : H)‖ ^ 2 := by
        rw [norm_smul, mul_pow]
      nlinarith [sq_nonneg ‖A x‖]
    have hnorm_le : ‖z‖ * ‖(x : H)‖ ≤ ‖z • (x : H) - A x‖ := by
      nlinarith [norm_nonneg z, norm_nonneg (x : H), norm_nonneg (z • (x : H) - A x)]
    calc (Real.sin θ * ‖z‖) * ‖(x : H)‖
        = Real.sin θ * (‖z‖ * ‖(x : H)‖) := by ring
      _ ≤ 1 * (‖z‖ * ‖(x : H)‖) :=
          mul_le_mul_of_nonneg_right (Real.sin_le_one θ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖z • (x : H) - A x‖ := by rwa [one_mul]
  · push Not at hre
    have harg_lt : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hsin_ge : Real.sin θ ≤ Real.sin |z.arg| :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) harg_lt.le hz.2.le
    have him_eq : |z.im| = ‖z‖ * Real.sin |z.arg| := by
      have hsin := Complex.sin_arg z
      have hpos : 0 ≤ Real.sin |z.arg| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      have habs_sin : |Real.sin z.arg| = Real.sin |z.arg| := by
        rcases le_or_gt 0 z.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (by rwa [abs_of_nonneg h] at hpos)]
        · rw [abs_of_neg h] at hpos ⊢; rw [Real.sin_neg] at hpos ⊢
          rw [abs_of_nonpos (by linarith)]
      rw [← habs_sin, hsin, abs_div, abs_of_pos (norm_pos_iff.mpr hz_ne),
        mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
    have hlower := hA.isFormalAdjoint.abs_im_mul_norm_le_norm_smul_sub z x
    have him_ge : Real.sin θ * ‖z‖ ≤ |z.im| := by
      rw [him_eq, mul_comm]; exact mul_le_mul_of_nonneg_left hsin_ge (norm_nonneg z)
    exact (mul_le_mul_of_nonneg_right him_ge (norm_nonneg (x : H))).trans
      (by simpa using hlower)

/-- Every nonnegative self-adjoint operator on a complex Hilbert space is sectorial of type `0`. -/
theorem of_isSelfAdjoint_nonneg {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hnonneg : ∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_ℂ) :
    IsSectorial A 0 := by
  refine ⟨le_rfl, Real.pi_pos, fun θ hθ0 hθπ ↦ ?_⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  refine ⟨fun z hz ↦ ?_, (Real.sin θ)⁻¹, inv_pos.mpr hsin_pos, fun z hz ↦ ?_⟩
  · have hz_ne : z ≠ 0 := fun h ↦ hz (by simp [h])
    exact hA.mem_continuousResolventSet_of_norm_le (mul_pos hsin_pos (norm_pos_iff.mpr hz_ne))
      (selfAdjoint_nonneg_lower_bound hA hnonneg hθ0 hz)
  · have hz_ne : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hle := hA.norm_resolvent_le_of_norm_le (mul_pos hsin_pos (norm_pos_iff.mpr hz_ne))
      (selfAdjoint_nonneg_lower_bound hA hnonneg hθ0 hz)
    rwa [mul_inv, ← div_eq_mul_inv] at hle

end Hilbert

end IsSectorial

end TauCeti

end
