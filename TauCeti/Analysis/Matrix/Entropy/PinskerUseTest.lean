/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy.Pinsker
public import TauCeti.Analysis.Matrix.Entropy.Diagonal

/-!
# Use test

Throwaway file.
-/

public section

open MeasureTheory InformationTheory
open scoped ComplexOrder

namespace Matrix

#check @relativeEntropy_diagonal_ofReal
#check @relativeEntropy_diagonal_measureReal
#check @PosSemidef.relativeEntropy_diagonal_diag_le
#check @PosSemidef.sq_traceNorm_le_two_mul_trace_mul_relativeEntropy
#check @PosSemidef.sq_traceNorm_le_two_mul_relativeEntropy

/-- The roadmap's check. -/
theorem use_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  let p : Fin 2 → ℝ := ![1, 0]
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hpsd (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) : (diagonal fun i ↦ (d i : ℂ)).PosSemidef :=
    .diagonal fun i ↦ RCLike.ofReal_nonneg.2 (hd i)
  have h := (hpsd p (by intro i; fin_cases i <;> simp [p])).sq_traceNorm_le_two_mul_relativeEntropy
    (hpsd q (by intro i; fin_cases i <;> simp [q])) (by simp [p, Fin.sum_univ_two])
    (by simp [q, Fin.sum_univ_two]; norm_num)
  simp only [← RCLike.ofReal_eq_complex_ofReal] at h
  rw [relativeEntropy_diagonal_ofReal (𝕜 := ℂ) (p := p) (q := q)
    (by intro i; fin_cases i <;> simp [q])] at h
  simp only [diagonal_sub, ← RCLike.ofReal_sub] at h
  rw [cfc_diagonal_ofReal (𝕜 := ℂ) (fun x : ℝ ↦ |x|) (fun i ↦ p i - q i)] at h
  norm_num [p, q, Fin.sum_univ_two, EReal.coe_le_coe_iff, trace_diagonal] at h
  linarith

/-- Faithfulness for density matrices. -/
theorem use_eq_of_relativeEntropy_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (h : relativeEntropy ρ σ = 0) : ρ = σ := by
  have hH : (ρ - σ).IsHermitian := hρ.1.sub hσ.1
  have hle := hρ.sq_traceNorm_le_two_mul_relativeEntropy hσ hρ1 hσ1
  rw [h, ← EReal.coe_zero, EReal.coe_le_coe_iff, hH.trace_cfc] at hle
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum, Complex.ofReal_re] at hle
  have h0 : ∑ i, |hH.eigenvalues i| = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _] at h0
  exact sub_eq_zero.1 (hH.eigenvalues_eq_zero_iff.1
    (funext fun i ↦ abs_eq_zero.1 (h0 i (Finset.mem_univ i))))

/-- For probability measures the diagonal relative entropy is exactly `klDiv`. -/
theorem use_probability {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [MeasurableSingletonClass n] (μ ν : Measure n) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    relativeEntropy (diagonal fun i ↦ (μ.real {i} : ℂ)) (diagonal fun i ↦ (ν.real {i} : ℂ)) =
      klDiv μ ν := by
  simpa using relativeEntropy_diagonal_measureReal (𝕜 := ℂ) μ ν

/-- Data processing for the standard measurement: the outcome laws. -/
theorem use_measurement {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [MeasurableSingletonClass n] {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (μ ν : Measure n) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i, (μ.real {i} : ℂ) = ρ i i) (hν : ∀ i, (ν.real {i} : ℂ) = σ i i) :
    (klDiv μ ν : EReal) ≤ relativeEntropy ρ σ := by
  rw [← use_probability, funext hμ, funext hν]
  exact hρ.relativeEntropy_diagonal_diag_le hσ

end Matrix
