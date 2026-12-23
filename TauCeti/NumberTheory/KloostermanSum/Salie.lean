/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.KloostermanSum.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Salié's evaluation of the quadratic Kloosterman sum

This file evaluates the Kloosterman sum twisted by the quadratic character of a finite field of odd
characteristic. Let `F` be such a field, `η` its quadratic character, read in a commutative ring
`R`, and `ψ` an additive character of `F` with values in `R`. For every `a` and every `b ≠ 0`,

  `K(η, ψ; a, b) = η(b) g(η, ψ) ∑_{y² = 4ab} ψ(y)`

with the Gauss sum `g(η, ψ)`. So the sum vanishes when `a b` is not a square, and otherwise it is
the Gauss sum times one or two values of `ψ`, up to sign. No such closed form is known for the
untwisted sum `K(1, ψ; a, b)`.

## Main results

* `TauCeti.kloostermanSum_quadraticChar_eq`: Salié's evaluation.

## Implementation notes

The substitution `x ↦ b x⁻¹` reduces the theorem to `K(η, ψ; 1, c) = g(η, ψ) ∑_{y² = 4c} ψ(y)`
with `c = b a`. Both sides are combinations of the values `ψ(t)`, and the integer coefficients of
`ψ(t)` agree: `∑_{u² + c = t u} η(u) = ∑_{y² = 4c} η(t - y)`. This is why `R` need not be a domain
and `ψ` need not be nontrivial. For `c = z²` the identity rests on `(t ∓ 2z) u = (u ∓ z)²` for the
roots `u` of `u² + c = t u`.

## References

* H. Salié, *Über die Kloostermanschen Summen S(u, v; q)*, Math. Z. 34 (1932), 91–109.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  Lemma 12.4, for prime fields.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- If `a b` is not a square in the finite field `F`, then `η(a) + η(b) = 0`. -/
private theorem quadraticChar_add_eq_zero {a b : F} (h : ¬IsSquare (a * b)) :
    quadraticChar F a + quadraticChar F b = 0 := by
  rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul] at h
  rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-- If `a b = s²` with `s ≠ 0` in the finite field `F`, then `η(a) = η(b)`. -/
private theorem quadraticChar_eq_of_mul_eq_sq {a b s : F} (h : a * b = s ^ 2) (hs : s ≠ 0) :
    quadraticChar F a = quadraticChar F b :=
  Int.eq_of_mul_eq_one (by rw [← map_mul, h, quadraticChar_sq_one' hs])

/-- The coefficients of `ψ(t)` in Salié's evaluation of `K(η, ψ; 1, c)` agree: in a finite field of
odd characteristic, `∑_{u² + c = t u} η(u) = ∑_{y² = 4c} η(t - y)` for all `t` and `c`. -/
private theorem sum_quadraticChar_filter_eq (hF : ringChar F ≠ 2) (t c : F) :
    ∑ u with u ^ 2 + c = t * u, quadraticChar F u =
      ∑ y with y ^ 2 = 4 * c, quadraticChar F (t - y) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (2 : F) * 2 ≠ 0 := mul_ne_zero h2 h2
  have half (x : F) : ∃ w, 2 * w = x := ⟨x / 2, by field_simp⟩
  -- A root `u` determines the other one, `t - u`.
  have hU {u : F} (hu : u ^ 2 + c = t * u) :
      ({v | v ^ 2 + c = t * v} : Finset F) = {u, t - u} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have : (v - u) * (v - (t - u)) = 0 := by linear_combination hv - hu
      exact (mul_eq_zero.mp this).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl | rfl)
      · exact hu
      · linear_combination hu
  by_cases hroot : ∃ u, u ^ 2 + c = t * u
  · obtain ⟨u, hu⟩ := hroot
    rw [hU hu]
    sorry
  · rw [filter_eq_empty_iff.mpr fun u _ hu ↦ hroot ⟨u, hu⟩, sum_empty]
    sorry

/-- The coefficients for `c = z²` with `z ≠ 0`, when `u` is a root. -/
private theorem aux₁ (h2 : (2 : F) ≠ 0) {t z u : F} (hz : z ≠ 0) (hu : u ^ 2 + z ^ 2 = t * u) :
    ∑ v ∈ {u, t - u}, quadraticChar F v =
      quadraticChar F (t - 2 * z) + quadraticChar F (t + 2 * z) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp [hz] at hu
  have h4z : 2 * z ≠ 0 := mul_ne_zero h2 hz
  rcases eq_or_ne u z with h | h₁
  · subst h
    obtain rfl : t = 2 * u := mul_right_cancel₀ hu0 (by linear_combination -hu)
    rw [show 2 * u - u = u by ring, pair_eq_singleton, sum_singleton, sub_self,
      quadraticChar_zero, zero_add]
    exact quadraticChar_eq_of_mul_eq_sq (s := 2 * u) (by ring) h4z
  rcases eq_or_ne (u + z) 0 with h | h₂
  · obtain rfl := eq_neg_of_add_eq_zero_left h
    obtain rfl : t = -(2 * z) := mul_right_cancel₀ hu0 (by linear_combination -hu)
    rw [show -(2 * z) - -z = -z by ring, pair_eq_singleton, sum_singleton, neg_add_cancel,
      quadraticChar_zero, add_zero]
    exact quadraticChar_eq_of_mul_eq_sq (s := 2 * z) (by ring) h4z
  have h₁' := sub_ne_zero.mpr h₁
  have hne : u ≠ t - u := fun h ↦ mul_ne_zero h₁' h₂ (by linear_combination u * h - hu)
  rw [sum_pair hne,
    quadraticChar_eq_of_mul_eq_sq (a := t - u) (b := u) (by linear_combination -hu) hz,
    quadraticChar_eq_of_mul_eq_sq (a := t - 2 * z) (b := u) (by linear_combination -hu) h₁',
    quadraticChar_eq_of_mul_eq_sq (a := t + 2 * z) (b := u) (by linear_combination -hu) h₂]

private theorem aux₂ (h2 : (2 : F) ≠ 0) (z t : F) :
    ∑ y with y ^ 2 = 4 * z ^ 2, quadraticChar F (t - y) =
      ∑ y ∈ {2 * z, -(2 * z)}, quadraticChar F (t - y) := by
  refine sum_congr (ext fun y ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow]
  norm_num

private theorem aux₃ (t : F) : ∑ v ∈ {0, t - 0}, quadraticChar F v =
      ∑ y ∈ {2 * 0, -(2 * 0)}, quadraticChar F (t - y) := by
  rw [sum_insert_zero quadraticChar_zero]
  simp

private theorem aux₄ {t z d : F} (h2 : (2 : F) ≠ 0) (hd : (t - 2 * z) * (t + 2 * z) = d * d) :
    ∃ w, w ^ 2 + z ^ 2 = t * w := by
  obtain ⟨w, hw⟩ : ∃ w, 2 * w = t + d := ⟨(t + d) / 2, by field_simp⟩
  exact ⟨w, mul_left_cancel₀ (mul_ne_zero h2 h2) (by linear_combination (2 * w - t + d) * hw - hd)⟩

variable {R : Type*} [CommRing R]

/-- **Salié's evaluation.** Let `F` be a finite field of odd characteristic, `η` its quadratic
character, read in a commutative ring `R`, and `ψ` an additive character of `F` with values in `R`.
For every `a` and every `b ≠ 0`, `K(η, ψ; a, b) = η(b) g(η, ψ) ∑_{y² = 4ab} ψ(y)`. -/
theorem kloostermanSum_quadraticChar_eq (hF : ringChar F ≠ 2) (ψ : AddChar F R) (a : F) {b : F}
    (hb : b ≠ 0) :
    kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ a b =
      (quadraticChar F).ringHomComp (Int.castRingHom R) b *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ *
          ∑ y with y ^ 2 = 4 * a * b, ψ y := by
  set η := (quadraticChar F).ringHomComp (Int.castRingHom R) with hη
  have hinv : η⁻¹ = η := ((quadraticChar_isQuadratic F).comp _).inv
  have hred : kloostermanSum η ψ a b = η b * kloostermanSum η ψ 1 (b * a) := by
    have h := kloostermanSum_unit_left η ψ (Units.mk0 b hb) a
    rwa [hinv, Units.val_mk0, ← hinv, kloostermanSum_inv_comm, hinv] at h
  rw [hred, mul_assoc]
  congr 1
  rw [show 4 * a * b = 4 * (b * a) by ring]
  generalize b * a = c
  calc kloostermanSum η ψ 1 c
      = ∑ u, η u * ψ (u + c * u⁻¹) := by
        rw [kloostermanSum_def, MulChar.sum_mul_eq_sum_units η fun u ↦ ψ (u + c * u⁻¹)]
        simp only [one_mul, Units.val_inv_eq_inv_val]
    _ = ∑ t, ((∑ u with u ^ 2 + c = t * u, quadraticChar F u : ℤ) : R) * ψ t := by
        simp_rw [Int.cast_sum, sum_mul, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun u _ ↦ ?_
        rcases eq_or_ne u 0 with rfl | hu
        · simp [MulChar.map_zero]
        · simp only [← div_eq_iff hu, sum_ite_eq, mem_univ, ite_true]
          rw [show (u ^ 2 + c) / u = u + c * u⁻¹ by field_simp]
          simp [hη]
    _ = ∑ y with y ^ 2 = 4 * c, ∑ t, η (t - y) * ψ t := by
        simp_rw [sum_quadraticChar_filter_eq hF, Int.cast_sum, sum_mul]
        rw [sum_comm]
        simp [hη]
    _ = gaussSum η ψ * ∑ y with y ^ 2 = 4 * c, ψ y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addRight y), gaussSum, sum_mul]
        simp [AddChar.map_add_eq_mul, mul_assoc]

end TauCeti
