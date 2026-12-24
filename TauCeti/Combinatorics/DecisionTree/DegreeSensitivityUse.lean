/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecisionTree.DegreeSensitivity
public import TauCeti.Combinatorics.DecisionTree.FullSensitivity
public import Mathlib.Analysis.Real.Sqrt

/-! # Use test -/

public section

open Finset MvPolynomial

namespace TauCeti

/-- info: 'TauCeti.exactDegree_le_sensitivity_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exactDegree_le_sensitivity_sq

example : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), exactDegree f ≤ sensitivity f ^ 2 :=
  @exactDegree_le_sensitivity_sq

example : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {m : ℕ} {e : Fin m ↪ Fin n} {a : Fin n → Bool}
    {z : Fin m → Bool}, sensitivityAt (fun y ↦ f (Function.extend e y a)) z ≤
      sensitivityAt f (Function.extend e z a) := @sensitivityAt_extend_le

example : ∀ {ι R : Type*} [CommRing R] {p : MvPolynomial ι R}, p ∈ restrictDegree ι R 1 →
    ∀ S : Finset ι, p.coeff (Finsupp.indicator S fun _ _ ↦ 1) =
      ∑ T ∈ S.powerset, (-1) ^ (#S - #T) * eval (Set.indicator T 1) p :=
  @MvPolynomial.coeff_indicator_eq_sum_powerset_eval

variable {n : ℕ} {f : (Fin n → Bool) → Bool}

/-- The roadmap's other form. -/
theorem use1 : √(exactDegree f) ≤ sensitivity f :=
  (Real.sqrt_le_left (Nat.cast_nonneg _)).2 (by exact_mod_cast exactDegree_le_sensitivity_sq f)

/-- Sensitivity zero means constant. -/
theorem use2 : sensitivity f = 0 ↔ ∃ b, f = fun _ ↦ b := by
  refine ⟨fun h ↦ exactDegree_eq_zero_iff.1 ?_, ?_⟩
  · simpa [h] using exactDegree_le_sensitivity_sq f
  · rintro ⟨b, rfl⟩
    simp

/-- A concrete function. -/
theorem use3 : exactDegree (andFn n) ≤ n ^ 2 := by
  simpa using exactDegree_le_sensitivity_sq (andFn n)

/-- The global form of the restriction lemma. -/
theorem use4 {m : ℕ} (e : Fin m ↪ Fin n) (a : Fin n → Bool) :
    sensitivity (fun y ↦ f (Function.extend e y a)) ≤ sensitivity f :=
  sensitivity_le_iff.2 fun _ ↦ sensitivityAt_extend_le.trans (sensitivityAt_le_sensitivity f _)

/-- The Möbius coefficients of the values on the cube are the coefficients. -/
theorem use5 {ι : Type*} [DecidableEq ι] {p : MvPolynomial ι ℝ} (hp : p ∈ restrictDegree ι ℝ 1)
    (S : Finset ι) : pseudoBoolCoeff (fun x ↦ eval (bit x) p) S =
      p.coeff (Finsupp.indicator S fun _ _ ↦ 1) := by
  rw [coeff_indicator_eq_sum_powerset_eval hp, pseudoBoolCoeff_def]
  refine sum_congr rfl fun T _ ↦ ?_
  congr 3
  ext i
  simp [Set.indicator_apply, bit_def]

/-- The hypothesis of the coefficient formula is needed. -/
theorem use6 : (X () ^ 2 : MvPolynomial Unit ℤ).coeff (Finsupp.indicator {()} fun _ _ ↦ 1) ≠
    ∑ T ∈ ({()} : Finset Unit).powerset,
      (-1) ^ (#({()} : Finset Unit) - #T) * eval (Set.indicator T 1) (X () ^ 2) := by
  have h1 : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ Finsupp.indicator {()} fun _ _ ↦ 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h ()
  have h2 : ({()} : Finset Unit).powerset = {∅, {()}} := by decide
  rw [coeff_X_pow, h2, sum_pair (by simp)]
  simp [h1.symm]

end TauCeti
