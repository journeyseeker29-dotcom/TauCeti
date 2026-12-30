/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div

/-!
# Geometric root chains of polynomials

This file defines the predicate `Polynomial.HasRootChain`, asserting that a scaled polynomial
`P(dX)` factors as a geometric chain `(∏ i ∈ Finset.range t, (X - C (q ^ i))) * S` whose cofactor
`S` divides a bounding polynomial `e`, and proves its basic algebraic properties over any
commutative ring.

## Main declarations

* `Polynomial.HasRootChain`: `P(dX)` factors as `(∏ i < t, (X - q ^ i)) * S` with `S ∣ e`.
* `Polynomial.hasRootChain_iff`: characterization lemma for `Polynomial.HasRootChain`.
* `Polynomial.HasRootChain.of_dvd`: monotonicity in the bounding polynomial `e`.
* `Polynomial.HasRootChain.zero_iff`: a length-`0` root chain is equivalent to `P(dX) ∣ e`.
* `Polynomial.HasRootChain.isRoot`: every `d * q ^ i` (`i < t`) is a root of `P`.
* `Polynomial.HasRootChain.exists_eq_prod_mul_comp`: unscaling `P(d'X)` when `d * d' = 1`.
* `Polynomial.exists_hasRootChain_eval_one_eq_one_of_map_eq_mul`: if the geometric chain divides
  the scaled polynomial and the factorization after a local homomorphism has a cofactor with unit
  value at `1`, the chain admits a bounding polynomial taking value `1` at `1`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/SphericalChainLemma.lean`
(`New.Patching.HasRootChain`). The normalization of the cofactor is the polynomial step of
`New.Selmer.eventually_exists_hasRootChain` in `src/New/Congruences/FirstOrder/HeckeStrings.lean`.
-/

public section

open Finset

namespace Polynomial

section HasRootChain

variable {R : Type*} [CommRing R]

/-- A polynomial `P` has a root chain of length `t` at scale `d` with ratio `q` and cofactor
dividing `e` if `P(dX) = (∏ i ∈ range t, (X - q ^ i)) * S` for some `S ∣ e`. -/
def HasRootChain (P e : R[X]) (q d : R) (t : ℕ) : Prop :=
  ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

/-- Characterization of `Polynomial.HasRootChain`. -/
theorem hasRootChain_iff {P e : R[X]} {q d : R} {t : ℕ} :
    P.HasRootChain e q d t ↔
      ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e :=
  .rfl

/-- Monotonicity of `Polynomial.HasRootChain` in the divisor bound `e`. -/
theorem HasRootChain.of_dvd {P e₁ e₂ : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e₁ q d t) (hdvd : e₁ ∣ e₂) : P.HasRootChain e₂ q d t :=
  let ⟨S, hS, hSe⟩ := h
  ⟨S, hS, hSe.trans hdvd⟩

/-- A root chain of length `0` is equivalent to `P(dX) ∣ e`. -/
@[simp]
theorem HasRootChain.zero_iff {P e : R[X]} {q d : R} :
    P.HasRootChain e q d 0 ↔ P.comp (C d * X) ∣ e := by
  simp [hasRootChain_iff]

/-- Every element `d * q ^ i` (`i < t`) of the chain is a root of `P`. -/
theorem HasRootChain.isRoot {P e : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e q d t) {i : ℕ} (hi : i < t) : P.IsRoot (d * q ^ i) := by
  obtain ⟨S, hS, -⟩ := h
  simpa [eval_prod, prod_eq_zero (f := fun x ↦ q ^ i - q ^ x) (mem_range.mpr hi) (sub_self _)]
    using congrArg (eval (q ^ i)) hS

/-- When `d * d' = 1`, a root chain `P.HasRootChain e q d' t` unscales to a factorization
`P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X)` with `S ∣ e`. -/
theorem HasRootChain.exists_eq_prod_mul_comp {P e : R[X]} {q d d' : R} {t : ℕ}
    (hd : d * d' = 1) (h : P.HasRootChain e q d' t) :
    ∃ S : R[X], P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X) ∧ S ∣ e := by
  obtain ⟨S, hS, hSe⟩ := h
  refine ⟨S, ?_, hSe⟩
  have hmul : (C d' * X).comp (C d * X) = X := by
    simp [← mul_assoc, ← C_mul, mul_comm d' d, hd]
  have hcomp := congrArg (·.comp (C d * X)) hS
  simpa [comp_assoc, hmul, prod_comp] using hcomp

/-- If the geometric chain divides `P(dX)` and its image under the local homomorphism `f` factors
out of the image of `P(dX)` with cofactor `T` whose value at `1` is a unit, then `P` has a root
chain with a bounding polynomial whose value at `1` is `1`. -/
theorem exists_hasRootChain_eval_one_eq_one_of_map_eq_mul {S : Type*} [Ring S]
    (f : R →+* S) [IsLocalHom f] {P : R[X]} {q d : R} {t : ℕ} {T : S[X]}
    (hdiv : (∏ i ∈ range t, (X - C (q ^ i))) ∣ P.comp (C d * X))
    (hmap : (P.comp (C d * X)).map f = (∏ i ∈ range t, (X - C (q ^ i))).map f * T)
    (hunit : IsUnit (T.eval 1)) :
    ∃ e : R[X], P.HasRootChain e q d t ∧ e.eval 1 = 1 := by
  let B : R[X] := ∏ i ∈ range t, (X - C (q ^ i))
  let Q : R[X] := P.comp (C d * X) /ₘ B
  have hB : B.Monic := by
    rw [B]
    exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (q ^ i)
  have hrem : P.comp (C d * X) %ₘ B = 0 := by
    rw [modByMonic_eq_zero_iff_dvd hB, B]
    exact hdiv
  have hQ : P.comp (C d * X) = B * Q := by
    simpa only [hrem, zero_add, Q] using (modByMonic_add_div (P.comp (C d * X)) B).symm
  have hQmap : Q.map f = T := by
    rw [Q, map_divByMonic f hB, hmap]
    simpa only [B] using mul_divByMonic_cancel_left T (hB.map f)
  have hEvalMap : (Q.map f).eval 1 = f (Q.eval 1) := by
    simpa only [map_one] using (eval_map_apply (p := Q) f (1 : R))
  have hQunit : IsUnit (Q.eval 1) := (isUnit_map_iff f _).mp (by rwa [← hEvalMap, hQmap])
  obtain ⟨a, ha⟩ := hQunit.exists_right_inv
  refine ⟨Q * C a, hasRootChain_iff.mpr ⟨Q, ?_, dvd_mul_right Q (C a)⟩, ?_⟩
  · simpa only [B] using hQ
  · rwa [eval_mul, eval_C]

end HasRootChain

end Polynomial
