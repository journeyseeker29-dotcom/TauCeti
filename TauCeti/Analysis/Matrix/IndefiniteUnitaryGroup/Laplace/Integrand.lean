/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Laplace.Localization
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.ZeroWeight

/-!
# Localization of the discrete-series Laplace integrand

For a Laplace datum of positive scale, if the sum of the squared Frobenius norms of the two
noncompact parts is at most `r²` with `0 ≤ r ≤ 1 / 6`, the value of the integrand is attained
where both components are within Frobenius distance `4r` of the identity.

## Main definitions

* `TauCeti.DiscreteSeries.laplaceIntegrand`: the phase-corrected product of two coefficients.

## Main results

* `TauCeti.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le`

Adapted from `src/New/Appendix/DiscreteSeries/{SteepParameters,Localization}.lean` of
<https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix
open scoped ComplexConjugate Matrix.Norms.Frobenius

namespace TauCeti.DiscreteSeries

local notation "U[" ε "]" => unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ))

variable {n m S : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  {ε : n → ℤˣ} {η : m → ℤˣ}

/-- The product of two Flensted–Jensen coefficients, conjugating the second and multiplying by
the exponential of the negative phase. -/
noncomputable def laplaceIntegrand (l : n → ℤ) (k : m → ℤ)
    (j : S → U[ε] × U[η]) (φ : S → ℂ) (s : S) : ℂ :=
  flenstedJensen ε l (j s).fst.val.val * conj (flenstedJensen η k (j s).snd.val.val) *
    Complex.exp (-φ s)

theorem laplaceIntegrand_def (l : n → ℤ) (k : m → ℤ)
    (j : S → U[ε] × U[η]) (φ : S → ℂ) (s : S) :
    laplaceIntegrand l k j φ s =
      flenstedJensen ε l (j s).fst.val.val * conj (flenstedJensen η k (j s).snd.val.val) *
        Complex.exp (-φ s) := (rfl)

/-- For a Laplace datum of positive scale and `0 ≤ r ≤ 1 / 6`, a total squared noncompact norm
at most `r²` lets both components come within `4r` of identity at the same integrand value. -/
theorem IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le {X : Type*}
    [Fintype X] [DecidableEq X] [Group S] {l : n → ℤ} {k : m → ℤ}
    {j : S →* U[ε] × U[η]} {τ : X ↪ m} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n}
    {φ : S →* Multiplicative ℂ}
    (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 0 < B) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 6⁻¹)
    {s : S} (hs : ‖noncompactPart ε (j s).fst.val.val‖ ^ 2 +
      ‖noncompactPart η (j s).snd.val.val‖ ^ 2 ≤ r ^ 2) :
    ∃ t : S, laplaceIntegrand l k j (fun s ↦ (φ s).toAdd) t =
      laplaceIntegrand l k j (fun s ↦ (φ s).toAdd) s ∧
      ‖(subOnePair j t).1‖ ≤ 4 * r ∧ ‖(subOnePair j t).2‖ ≤ 4 * r := by
  obtain ⟨u, -, s₀, hblock, hφ, hnear⟩ := h.exists_frobenius_norm_subOnePair_mul_le hB hr hr' hs
  have hleft := congrArg Prod.fst hblock
  have hright := congrArg Prod.snd hblock
  rw [subOnePair_fst, conjTranspose_submatrix, conjTranspose_one, Matrix.mul_assoc] at hleft
  rw [subOnePair_snd, conjTranspose_submatrix, conjTranspose_one, Matrix.mul_assoc] at hright
  have h₁ := flenstedJensen_mul_eq_of_sub_one_eq_submatrix_one_mul
    h.sign_inl h.weight_inl hleft (j s).fst.val.val
  have h₂ := flenstedJensen_mul_eq_of_sub_one_eq_submatrix_one_mul
    (fun x ↦ (h.sign_weight_right x).1) (fun x ↦ (h.sign_weight_right x).2)
    hright (j s).snd.val.val
  have hphase : φ (s₀ * s) = φ s := by rw [map_mul, toAdd_eq_zero.1 hφ, one_mul]
  refine ⟨s₀ * s, ?_, hnear⟩
  simp only [laplaceIntegrand_def, hphase, map_mul, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul,
    Units.val_mul, h₁, h₂]

end TauCeti.DiscreteSeries
