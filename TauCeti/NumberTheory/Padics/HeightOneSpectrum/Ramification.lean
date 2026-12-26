/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# Adic valuations of rational numbers

The adic valuation of a nonzero rational number `q` at the prime `p` of `ℤ` is
`exp (-v_p(q))`, where `v_p` is Mathlib's `padicValRat`. In an extension `B / ℤ` of Dedekind
domains the valuation of `q` at a prime `w` above `p` is therefore `exp (-e v_p(q))`, where `e` is
the ramification index of `w` over `ℤ`.

## Main results

* `Rat.HeightOneSpectrum.valuation_eq_exp_neg_padicValRat`: the valuation of a nonzero rational at
  a height-one prime of a ring of integers of `ℚ`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_rat`: the valuation of a nonzero
  rational at a prime of an extension of `ℤ`.
-/

public section

open IsDedekindDomain WithZero

/-- The valuation of a nonzero rational number `x` at a height-one prime `v` of a ring of integers
of `ℚ` is `exp (-v_p(x))`, for `p` the rational prime corresponding to `v`. -/
theorem Rat.HeightOneSpectrum.valuation_eq_exp_neg_padicValRat {R : Type*} [CommRing R]
    [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ] [IsDedekindDomain R] [IsFractionRing R ℚ]
    (v : HeightOneSpectrum R) {x : ℚ} (hx : x ≠ 0) :
    v.valuation ℚ x = exp (-padicValRat (natGenerator v) x) := by
  have hp0 : (natGenerator v : ℚ) ≠ 0 := by exact_mod_cast (prime_natGenerator v).ne_zero
  set k := padicValRat (natGenerator v) x with hk
  -- `x = p ^ k * u` with `u` a unit at `v`.
  have hu : v.valuation ℚ (x * (natGenerator v : ℚ) ^ (-k)) = 1 := by
    rw [valuation_eq_one_iff_padicValRat_eq_zero v (mul_ne_zero hx (zpow_ne_zero _ hp0)),
      coe_primesEquiv, padicValRat.mul hx (zpow_ne_zero _ hp0), padicValRat.zpow,
      padicValRat.self (prime_natGenerator v).one_lt, ← hk]
    ring
  rw [map_mul, map_zpow₀, valuation_natGenerator, ← exp_zsmul] at hu
  rw [eq_inv_of_mul_eq_one_left hu, inv_exp]
  simp

namespace IsDedekindDomain.HeightOneSpectrum

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L]

/-- Let `w` be a prime above `p` of an extension `B` of `ℤ`, with fraction field `L`. The `w`-adic
valuation of a nonzero rational number `q` is `exp (-e v_p(q))`, where `e` is the ramification index
of `w` over `ℤ`. -/
theorem valuation_algebraMap_rat (w : HeightOneSpectrum B) {p : ℕ} [hp : Fact p.Prime]
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {q : ℚ} (hq : q ≠ 0) :
    w.valuation L (algebraMap ℚ L q) =
      exp (-(w.asIdeal.ramificationIdx ℤ * padicValRat p q)) := by
  let v : HeightOneSpectrum ℤ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp.out⟩
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} :=
    Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm ⟨p, hp.out⟩
  have hvp : Rat.HeightOneSpectrum.natGenerator v = p :=
    Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm ⟨p, hp.out⟩
  have : w.asIdeal.LiesOver v.asIdeal := hv ▸ inferInstance
  have : CharZero L := algebraRat.charZero L
  have : CharZero B := (RingHom.charZero_iff (IsFractionRing.injective B L)).mpr inferInstance
  rw [← valuation_liesOver L v w, Rat.HeightOneSpectrum.valuation_eq_exp_neg_padicValRat v hq, hvp,
    ← exp_nsmul]
  simp

end IsDedekindDomain.HeightOneSpectrum
