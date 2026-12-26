/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
public import TauCeti.NumberTheory.Redei.ConicField
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.Embeddings
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.SquareRoot
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Inertia

/-!
# Ramification of conic fields at odd primes

Let `F` be the conic field of `(a, b)` at a point `(x, y, z)` of `x² - a y² - b z² = 0` over `ℚ`, so
`F = ℚ(√a, √b, √β)` with `β = x + y √a` (`TauCeti.IsConicFieldOf`). It is cyclic of degree four
over `ℚ(√(ab))`. The Rédei symbol is defined by conic fields that are as little ramified as
possible over `ℚ(√(ab))`, and these are found by twisting: replacing `(x, y, z)` by
`(t x, t y, t z)` for a rational number `t` replaces `β` by `t β`. This file treats the odd primes.

* If `p` is odd and `v_p(ab)` is odd, then `ℚ(√(ab)) ⊆ F` is unramified over `p` for every point
  (here `a` and `b` are not squares).
* If `p` is odd and `v_p(a)`, `v_p(b)` are even, then `p` is unramified in `F` exactly when `β` has
  even valuation at a prime of `ℚ(√a)` above `p`. So a twist by `t` changes whether `p` is
  unramified exactly when `v_p(t)` is odd.

## Main definitions

* `TauCeti.IsUnramifiedOverQuadAt d F p`: the extension `ℚ(√d) ⊆ F` is unramified over `p`.

## Main results

* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_of_odd_mul`: the first statement above.
* `TauCeti.IsConicFieldOf.ramificationIdxIn_eq_one_iff_even_log`: the criterion in terms of `β`.
* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_twist_iff`: the effect of a twist.
* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_of_dvd` and
  `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_iff_not_twist_oddPrimeDiscriminant`: for
  squarefree integers `a`, `b` and an odd prime `p ∤ b`, the prime `p` is unramified if `p ∣ a`, and
  otherwise it is unramified for exactly one of a point and its twist by `p* = ±p ≡ 1 mod 4`.

The proofs compute inertia groups. An inertia element at an odd prime cannot change the sign of a
unit, so it fixes a square root as soon as it fixes an element of the same valuation.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Proposition 7.2;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField Polynomial WithZero

namespace TauCeti

/-! ### Inertia groups of conic fields -/

section Core

/-- On the conic, `x + y √a` is nonzero if `a` is not a square and `b, z ≠ 0`. -/
private theorem add_mul_ne_zero {L : Type*} [Field L] [Algebra ℚ L] {a b x y z : ℚ} {s : L}
    (ha : ¬IsSquare a) (hb : b ≠ 0) (hz : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (hs : s ^ 2 = algebraMap ℚ L a) : algebraMap ℚ L x + algebraMap ℚ L y * s ≠ 0 := fun h0 ↦ by
  obtain ⟨rfl, rfl⟩ := (algebraMap_add_algebraMap_mul_eq_zero_iff ha hs).mp h0
  simp [hb, hz] at hpt

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]
  {a b x y z : ℚ} {sa sb r : F}

/-- If `v_p(a)` is odd and `v_p(b)` is even, then at a point of `x² = a y² + b z²` with `y, z ≠ 0`
the term `a y²` has strictly larger valuation than `x²`. -/
private theorem padicValRat_sq_lt (ha : Odd (padicValRat p a)) (hb : Even (padicValRat p b))
    (hb0 : b ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    x ≠ 0 ∧ padicValRat p (x ^ 2) < padicValRat p (a * y ^ 2) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 : padicValRat p (a * y ^ 2) = padicValRat p a + 2 * padicValRat p y := by
    rw [padicValRat.mul ha0 (pow_ne_zero 2 hy), padicValRat.pow]; simp
  have h2 : padicValRat p (b * z ^ 2) = padicValRat p b + 2 * padicValRat p z := by
    rw [padicValRat.mul hb0 (pow_ne_zero 2 hz), padicValRat.pow]; simp
  have hx2 : x ^ 2 = a * y ^ 2 + b * z ^ 2 := by linear_combination hpt
  have hne : padicValRat p (a * y ^ 2) ≠ padicValRat p (b * z ^ 2) := by
    rw [h1, h2]; intro h; grind
  have hx : x ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [show a * y ^ 2 = -(b * z ^ 2) by linear_combination -hpt, padicValRat.neg]
  refine ⟨hx, ?_⟩
  have h3 : padicValRat p (x ^ 2) = 2 * padicValRat p x := by rw [padicValRat.pow]; simp
  have hmin := padicValRat.add_eq_min (p := p) (hx2 ▸ pow_ne_zero 2 hx)
    (mul_ne_zero ha0 (pow_ne_zero 2 hy)) (mul_ne_zero hb0 (pow_ne_zero 2 hz)) hne
  rw [← hx2] at hmin
  rw [h1, h2, h3] at *
  rcases min_choice (padicValRat p a + 2 * padicValRat p y)
    (padicValRat p b + 2 * padicValRat p z) with h | h <;> grind

variable (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]

/-- An inertia element at an odd prime that fixes `sa` also fixes a square root `r` of `x + y sa`,
as soon as it fixes an element `c` with `v(c)² = v(x + y sa)`. -/
private theorem apply_eq_self_of_sq_eq (hp2 : p ≠ 2)
    (hr : r ^ 2 = algebraMap ℚ F x + algebraMap ℚ F y * sa) {σ : F ≃ₐ[ℚ] F}
    (hσ : σ ∈ w.asIdeal.inertia (F ≃ₐ[ℚ] F)) (hσa : σ sa = sa) {c : F} (hc : σ c = c)
    (hcr : w.valuation F c ^ 2 = w.valuation F (algebraMap ℚ F x + algebraMap ℚ F y * sa)) :
    σ r = r := by
  rw [← AlgEquiv.smul_def] at hc ⊢
  refine HeightOneSpectrum.smul_eq_self_of_mem_inertia_of_valuation_eq
    (two_notMem_asIdeal_of_liesOver w hp.out hp2) hσ ?_ hc
    ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp ?_)
  · refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [AlgEquiv.smul_def, ← map_pow, hr, map_add, map_mul, σ.commutes, σ.commutes, hσa]
  · rw [← map_pow, hr, hcr]

/-- The valuation of `x + y sa` is that of `x` if `v_p(a)` is odd and `v_p(b)` is even. -/
private theorem valuation_add_mul_eq (hsa : sa ^ 2 = algebraMap ℚ F a)
    (ha : Odd (padicValRat p a)) (hb : Even (padicValRat p b)) (hb0 : b ≠ 0) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    x ≠ 0 ∧ w.valuation F (algebraMap ℚ F x + algebraMap ℚ F y * sa) =
      w.valuation F (algebraMap ℚ F x) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have he : 0 < w.asIdeal.ramificationIdx ℤ := w.asIdeal.ramificationIdx_pos ℤ
  rcases eq_or_ne y 0 with rfl | hy
  · refine ⟨?_, by simp⟩
    rintro rfl
    simp [hb0, hz] at hpt
  obtain ⟨hx, hlt⟩ := padicValRat_sq_lt ha hb hb0 hy hz hpt
  refine ⟨hx, Valuation.map_add_eq_of_lt_left _ ?_⟩
  refine (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
  rw [← map_pow, ← map_pow, mul_pow, hsa, ← map_pow, ← map_mul, ← map_pow, mul_comm (y ^ 2),
    w.valuation_algebraMap_rat (p := p) (mul_ne_zero ha0 (pow_ne_zero 2 hy)),
    w.valuation_algebraMap_rat (p := p) (pow_ne_zero 2 hx), exp_lt_exp, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left hlt (by exact_mod_cast he)

/-- The ramification index at `p` of a conic field of `(a, b)` is two if `v_p(a)` is odd and
`v_p(b)` is even. -/
private theorem ramificationIdx_eq_two [IsGalois ℚ F] (hp2 : p ≠ 2)
    (hsa : sa ^ 2 = algebraMap ℚ F a) (hsb : sb ^ 2 = algebraMap ℚ F b)
    (hr : r ^ 2 = algebraMap ℚ F x + algebraMap ℚ F y * sa) (htop : adjoin ℚ {sa, sb, r} = ⊤)
    (ha : Odd (padicValRat p a)) (hb : Even (padicValRat p b)) (hb0 : b ≠ 0) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : w.asIdeal.ramificationIdx ℤ = 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- The ramification index is even, since `v_p(a)` is odd and `a` is a square in `F`.
  have hdvd := two_dvd_ramificationIdx_of_odd_padicValRat w hsa ha
  -- The inertia group has at most two elements, since only its identity fixes `sa`.
  have hle : Nat.card (w.asIdeal.inertia (F ≃ₐ[ℚ] F)) ≤ 2 ^ 1 := by
    refine Subgroup.card_le_two_pow_of_forall_apply_eq_self _ (y := fun _ : Fin 1 ↦ sa)
      (c := fun _ ↦ a) (fun _ ↦ hsa) fun σ hσ hfix ↦ ?_
    have hσa : σ sa = sa := hfix 0
    obtain ⟨hx, hval⟩ := valuation_add_mul_eq w hsa ha hb hb0 hz hpt
    obtain ⟨m, hm⟩ := ha
    set k := padicValRat p x with hk
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
    rintro _ (rfl | rfl | rfl)
    · exact hσa
    · exact apply_eq_self_of_mem_inertia_of_even_padicValRat w hp2 hsb hb hσ
    -- `(sa / p ^ m) ^ k` has the square root of the valuation of `x`, where `v_p(a) = 2 m + 1`.
    · refine apply_eq_self_of_sq_eq w hp2 hr hσ hσa
        (c := sa ^ k * algebraMap ℚ F ((p : ℚ) ^ (-(m * k)))) ?_ ?_
      · rw [map_mul, map_zpow₀, hσa, σ.commutes]
      · have hc : (sa ^ k * algebraMap ℚ F ((p : ℚ) ^ (-(m * k)))) ^ 2 =
            algebraMap ℚ F (a ^ k * ((p : ℚ) ^ (-(m * k))) ^ 2) := by
          rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hsa,
            map_mul, map_zpow₀ _ a, map_pow]
        rw [hval, ← map_pow, hc,
          w.valuation_algebraMap_rat (p := p)
            (mul_ne_zero (zpow_ne_zero _ ha0) (pow_ne_zero 2 (zpow_ne_zero _ hp0))),
          w.valuation_algebraMap_rat (p := p) hx,
          padicValRat.mul (zpow_ne_zero _ ha0) (pow_ne_zero 2 (zpow_ne_zero _ hp0)),
          padicValRat.pow, padicValRat.zpow, padicValRat.zpow, padicValRat.self hp.out.one_lt,
          hm, ← hk]
        congr 1
        push_cast
        ring
  rw [Ideal.card_inertia_eq_ramificationIdx ℤ] at hle
  exact le_antisymm hle (Nat.le_of_dvd (w.asIdeal.ramificationIdx_pos ℤ) hdvd)

variable {L : Type*} [Field L] [NumberField L] [Algebra L F] {s : L}
  (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
  [w.asIdeal.LiesOver v.asIdeal]

/-- If `v_p(a)` and `v_p(b)` are even, a conic field of `(a, b)` is unramified at `p` exactly when
the valuation of `x + y √a` at a prime of `ℚ(√a)` above `p` is even. -/
private theorem ramificationIdx_eq_one_iff [IsGalois ℚ F] (hp2 : p ≠ 2)
    (hs : s ^ 2 = algebraMap ℚ L a) (hL : adjoin ℚ {s} = ⊤) (hsb : sb ^ 2 = algebraMap ℚ F b)
    (hr : r ^ 2 = algebraMap ℚ F x + algebraMap ℚ F y * algebraMap L F s)
    (htop : adjoin ℚ {algebraMap L F s, sb, r} = ⊤)
    (ha : Even (padicValRat p a)) (hb : Even (padicValRat p b))
    (hβ : algebraMap ℚ L x + algebraMap ℚ L y * s ≠ 0) :
    w.asIdeal.ramificationIdx ℤ = 1 ↔
      Even (log (v.valuation L (algebraMap ℚ L x + algebraMap ℚ L y * s))) := by
  set β := algebraMap ℚ L x + algebraMap ℚ L y * s with hβdef
  have hβF : algebraMap ℚ F x + algebraMap ℚ F y * algebraMap L F s = algebraMap L F β := by
    rw [hβdef, map_add, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hsa : algebraMap L F s ^ 2 = algebraMap ℚ F a := by
    rw [← map_pow, hs, ← IsScalarTower.algebraMap_apply]
  have hv1 := ramificationIdx_eq_one_of_even_padicValRat v hp2 hs hL ha
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- `p` is a uniformizer at `v`, so the ramification index of `w` over `ℤ` is that over `𝓞 L`.
  have he : w.asIdeal.ramificationIdx ℤ = w.asIdeal.ramificationIdx (𝓞 L) := by
    have h := HeightOneSpectrum.valuation_liesOver F v w (algebraMap ℚ L p)
    rw [← IsScalarTower.algebraMap_apply, w.valuation_algebraMap_rat (p := p) hp0,
      v.valuation_algebraMap_rat (p := p) hp0, hv1, ← exp_nsmul, exp_inj,
      padicValRat.self hp.out.one_lt] at h
    simp only [nsmul_eq_mul] at h
    push_cast at h
    omega
  have hw := HeightOneSpectrum.valuation_liesOver F v w β
  rw [← he] at hw
  refine ⟨fun h1 ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [h1, pow_one, ← hβF, ← hr, map_pow] at hw
    rw [hw, log_pow]
    exact ⟨_, two_nsmul _⟩
  · rw [← Ideal.card_inertia_eq_ramificationIdx ℤ (F ≃ₐ[ℚ] F) w.asIdeal, Subgroup.card_eq_one,
      eq_bot_iff]
    refine fun σ hσ ↦ TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
    have hσa := apply_eq_self_of_mem_inertia_of_even_padicValRat w hp2 hsa ha hσ
    rintro _ (rfl | rfl | rfl)
    · exact hσa
    · exact apply_eq_self_of_mem_inertia_of_even_padicValRat w hp2 hsb hb hσ
    · refine apply_eq_self_of_sq_eq w hp2 hr hσ hσa (σ.commutes ((p : ℚ) ^ (-k))) ?_
      have hvβ : v.valuation L β = exp (k + k) := by
        rw [← hk, exp_log ((Valuation.ne_zero_iff _).mpr hβ)]
      rw [hβF, ← hw, hvβ,
        w.valuation_algebraMap_rat (p := p) (zpow_ne_zero _ hp0), padicValRat.zpow,
        padicValRat.self hp.out.one_lt, ← exp_nsmul, ← exp_nsmul]
      congr 1
      simp only [nsmul_eq_mul]
      push_cast
      ring

end Core

/-! ### Unramifiedness over a quadratic field -/

/-- `ℚ(√d) ⊆ F` is unramified over the rational prime `p`: the ramification index of `p` in `F` is
the ramification index of `p` in `ℚ(√d)`, which for squarefree `d` is `2` if `p` divides the
fundamental discriminant of `d` and `1` otherwise. The ramification index in `F` is Mathlib's
`Ideal.ramificationIdxIn`, the common value at the primes above `p` when `F` is Galois over `ℚ`. -/
def IsUnramifiedOverQuadAt (d : ℤ) (F : Type*) [Field F] (p : ℕ) : Prop :=
  (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) =
    if (p : ℤ) ∣ Multiquadratic.fundamentalDiscriminant d then 2 else 1

variable {F : Type*} [Field F] {p : ℕ}

/-- The defining unfolding of `TauCeti.IsUnramifiedOverQuadAt`. -/
theorem isUnramifiedOverQuadAt_iff {d : ℤ} :
    IsUnramifiedOverQuadAt d F p ↔ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) =
      if (p : ℤ) ∣ Multiquadratic.fundamentalDiscriminant d then 2 else 1 :=
  Iff.rfl

variable [hp : Fact p.Prime]

/-- For an odd prime `p` and a nonzero rational number `q`, the extension `ℚ(√q) ⊆ F` is unramified
over `p` exactly when the ramification index of `p` in `F` is `2` if `v_p(q)` is odd and `1` if it
is even. -/
theorem isUnramifiedOverQuadAt_squarefreePart_iff (hp2 : p ≠ 2) {q : ℚ} (hq : q ≠ 0) :
    IsUnramifiedOverQuadAt q.squarefreePart F p ↔
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) =
        if Odd (padicValRat p q) then 2 else 1 := by
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)
  simp only [isUnramifiedOverQuadAt_iff, Multiquadratic.dvd_fundamentalDiscriminant_iff hcop,
    Rat.prime_dvd_squarefreePart_iff hq]

namespace IsConicFieldOf

variable [NumberField F] {a b x y z : ℚ}

/-- **A conic field is ramified at the primes of odd valuation of `a`.** Let `p` be an odd prime
with `v_p(a)` odd and `v_p(b)` even. Then `p` has ramification index two in every conic field of
`(a, b)`. -/
theorem ramificationIdxIn_eq_two (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (ha : Odd (padicValRat p a)) (hb : Even (padicValRat p b)) (hb0 : b ≠ 0) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 2 := by
  have := h.isGalois
  have hz : z ≠ 0 := h.z_ne_zero fun ⟨c, hc⟩ ↦ by
    rw [hc, ← pow_two, padicValRat.pow] at ha
    exact Int.not_even_iff_odd.mpr ha (by simp)
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := F) p hp.out
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (F ≃ₐ[ℚ] F)]
  exact ramificationIdx_eq_two ⟨P, hP, hP0⟩ hp2 hsa hsb hr htop ha hb hb0 hz hpt

/-- **Ramification of a conic field away from `a` and `b`.** Let `p` be an odd prime with `v_p(a)`
and `v_p(b)` even, let `F` be a conic field of `(a, b)` at `(x, y, z)`, and let `L = ℚ(s)` be a
subfield of `F` with `s ^ 2 = a`. Then `p` is unramified in `F` exactly when `x + y s` has even
valuation at `v`, for any one prime `v` of `L` above `p`. -/
theorem ramificationIdxIn_eq_one_iff_even_log (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (ha : Even (padicValRat p a)) (hb : Even (padicValRat p b)) (ha' : ¬IsSquare a) (hb0 : b ≠ 0)
    {L : Type*} [Field L] [NumberField L] [Algebra L F] {s : L} (hs : s ^ 2 = algebraMap ℚ L a)
    (hL : adjoin ℚ {s} = ⊤) (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1 ↔
      Even (log (v.valuation L (algebraMap ℚ L x + algebraMap ℚ L y * s))) := by
  have := h.isGalois
  have hz : z ≠ 0 := h.z_ne_zero ha'
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  obtain ⟨⟨P, hP, hPv⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 F)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
  have hPp : P.LiesOver (Ideal.span {(p : ℤ)}) := .trans P v.asIdeal _
  let w : HeightOneSpectrum (𝓞 F) := ⟨P, hP, hP0⟩
  have : w.asIdeal.LiesOver v.asIdeal := hPv
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (F ≃ₐ[ℚ] F)]
  have hsF : algebraMap L F s ^ 2 = sa ^ 2 := by
    rw [hsa, ← map_pow, hs, ← IsScalarTower.algebraMap_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsF with rfl | hneg
  · exact ramificationIdx_eq_one_iff w v hp2 hs hL hsb hr htop ha hb
      (add_mul_ne_zero ha' hb0 hz hpt hs)
  -- If `s` is the other square root of `a`, compare with `x - y s`: the product
  -- `(x + y s) (x - y s) = b z²` has even valuation.
  obtain rfl : sa = algebraMap L F (-s) := by rw [map_neg, hneg, neg_neg]
  have hs' : (-s) ^ 2 = algebraMap ℚ L a := by rw [neg_sq, hs]
  have hL' : adjoin ℚ {-s} = ⊤ := by
    rw [eq_top_iff, ← hL, adjoin_simple_le_iff]
    simpa using neg_mem (mem_adjoin_simple_self ℚ (-s))
  refine (ramificationIdx_eq_one_iff w v hp2 hs' hL' hsb hr htop ha hb
    (add_mul_ne_zero ha' hb0 hz hpt hs')).trans ?_
  have hprod : (algebraMap ℚ L x + algebraMap ℚ L y * s) *
      (algebraMap ℚ L x + algebraMap ℚ L y * -s) = algebraMap ℚ L (b * z ^ 2) := by
    have hpt' := congrArg (algebraMap ℚ L) hpt
    simp only [map_sub, map_mul, map_pow, map_zero] at hpt' ⊢
    linear_combination hpt' - algebraMap ℚ L y ^ 2 * hs
  have heven : Even (log (v.valuation L (algebraMap ℚ L x + algebraMap ℚ L y * s)) +
      log (v.valuation L (algebraMap ℚ L x + algebraMap ℚ L y * -s))) := by
    rw [← log_mul ((Valuation.ne_zero_iff _).mpr (add_mul_ne_zero ha' hb0 hz hpt hs))
      ((Valuation.ne_zero_iff _).mpr (add_mul_ne_zero ha' hb0 hz hpt hs')), ← map_mul, hprod,
      v.valuation_algebraMap_rat (p := p) (mul_ne_zero hb0 (pow_ne_zero 2 hz)), log_exp,
      padicValRat.mul hb0 (pow_ne_zero 2 hz), padicValRat.pow, even_neg]
    exact (hb.add (even_two.mul_right _)).mul_left _
  exact (Int.even_add.mp heven).symm

/-- **Conic fields at the primes dividing one of `a`, `b`.** Let `a`, `b` be rational numbers that
are not squares, and let `p` be an odd prime at which `ab` has odd valuation. Then every conic field
of `(a, b)` is unramified over `ℚ(√(ab))` at `p`. -/
theorem isUnramifiedOverQuadAt_of_odd_mul (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) (hab : Odd (padicValRat p (a * b))) :
    IsUnramifiedOverQuadAt (a * b).squarefreePart F p := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  rw [isUnramifiedOverQuadAt_squarefreePart_iff hp2 (mul_ne_zero ha0 hb0), ite_eq_left hab]
  rw [padicValRat.mul ha0 hb0, Int.odd_add] at hab
  rcases Int.even_or_odd (padicValRat p a) with hpa | hpa
  · refine (h.swap ha hb).ramificationIdxIn_eq_two hp2 ?_ hpa ha0
    exact Int.not_even_iff_odd.mp fun hpb ↦ Int.not_even_iff_odd.mpr (hab.mpr hpb) hpa
  · exact h.ramificationIdxIn_eq_two hp2 hpa (hab.mp hpa) hb0

/-- **Twisting a conic field at an odd prime.** Let `p` be an odd prime with `v_p(a)` and `v_p(b)`
even, let `F` be a conic field of `(a, b)` at `(x, y, z)`, and `F'` one at the twisted point
`(t x, t y, t z)`. If `v_p(t)` is even, then `F` and `F'` are both ramified or both unramified at
`p`; if `v_p(t)` is odd, then exactly one of them is unramified at `p`. -/
theorem ramificationIdxIn_twist_eq_one_iff (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (ha : Even (padicValRat p a)) (hb : Even (padicValRat p b)) (ha' : ¬IsSquare a) (hb0 : b ≠ 0)
    {t : ℚ} (ht : t ≠ 0) {F' : Type*} [Field F'] [NumberField F']
    (h' : IsConicFieldOf a b (t * x) (t * y) (t * z) F') :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F') = 1 ↔
      ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1 ↔ Even (padicValRat p t)) := by
  obtain ⟨-, hpt, sa, -, -, hsa, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨-, -, sa', -, -, hsa', -⟩ := isConicFieldOf_iff.mp h'
  -- The field `L = ℚ(√a)` embeds in both conic fields; fix one prime `v` of `L` above `p`.
  let L := adjoin ℚ {sa}
  let s : L := AdjoinSimple.gen ℚ sa
  have hs : s ^ 2 = algebraMap ℚ L a := (algebraMap L F).injective (by
    rw [map_pow, AdjoinSimple.algebraMap_gen, hsa, ← IsScalarTower.algebraMap_apply])
  have hL : adjoin ℚ {s} = ⊤ := adjoin_adjoinSimple_gen_eq_top sa
  obtain ⟨φ⟩ : Nonempty (L →ₐ[ℚ] F') := by
    refine nonempty_algHom_of_minpoly_dvd hL (f := X ^ 2 - C a) (X_pow_sub_C_ne_zero two_pos a)
      (minpoly.dvd _ _ (by simp [hs])) ?_
    have hfac : (X ^ 2 - C a).map (algebraMap ℚ F') = (X - C sa') * (X + C sa') := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hsa', C_pow]
      ring
    exact hfac ▸ (Splits.X_sub_C sa').mul (Splits.X_add_C sa')
  let _ : Algebra L F' := φ.toRingHom.toAlgebra
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  have hβ := add_mul_ne_zero ha' hb0 (h.z_ne_zero ha') hpt hs
  rw [h.ramificationIdxIn_eq_one_iff_even_log hp2 ha hb ha' hb0 hs hL v,
    h'.ramificationIdxIn_eq_one_iff_even_log hp2 ha hb ha' hb0 hs hL v,
    show algebraMap ℚ L (t * x) + algebraMap ℚ L (t * y) * s =
      algebraMap ℚ L t * (algebraMap ℚ L x + algebraMap ℚ L y * s) by simp only [map_mul]; ring,
    map_mul, log_mul (by simpa using ht) ((Valuation.ne_zero_iff _).mpr hβ),
    v.valuation_algebraMap_rat (p := p) ht,
    ramificationIdx_eq_one_of_even_padicValRat v hp2 hs hL ha, log_exp, Nat.cast_one, one_mul,
    Int.even_add, even_neg]
  exact iff_comm

/-- **Twisting a conic field at an odd prime**, for unramifiedness over `ℚ(√(ab))`: if `v_p(a)` and
`v_p(b)` are even, the twist by `t` changes whether the conic field is unramified over `ℚ(√(ab))`
at `p` exactly when `v_p(t)` is odd. -/
theorem isUnramifiedOverQuadAt_twist_iff (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (ha : Even (padicValRat p a)) (hb : Even (padicValRat p b)) (ha' : ¬IsSquare a) (hb0 : b ≠ 0)
    {t : ℚ} (ht : t ≠ 0) {F' : Type*} [Field F'] [NumberField F']
    (h' : IsConicFieldOf a b (t * x) (t * y) (t * z) F') :
    IsUnramifiedOverQuadAt (a * b).squarefreePart F' p ↔
      (IsUnramifiedOverQuadAt (a * b).squarefreePart F p ↔ Even (padicValRat p t)) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha' ⟨0, by simp⟩
  have hab : ¬Odd (padicValRat p (a * b)) := by
    rw [padicValRat.mul ha0 hb0, Int.not_odd_iff_even]
    exact ha.add hb
  simp only [isUnramifiedOverQuadAt_squarefreePart_iff hp2 (mul_ne_zero ha0 hb0),
    ite_eq_right hab]
  exact h.ramificationIdxIn_twist_eq_one_iff hp2 ha hb ha' hb0 ht h'

end IsConicFieldOf

/-! ### Squarefree integers -/

/-- A squarefree integer has odd `p`-adic valuation exactly when `p` divides it. -/
private theorem odd_padicValRat_iff_dvd {n : ℤ} (hn : Squarefree n) :
    Odd (padicValRat p (n : ℚ)) ↔ (p : ℤ) ∣ n := by
  rw [← Rat.prime_dvd_squarefreePart_iff (Int.cast_ne_zero.mpr hn.ne_zero),
    Rat.squarefreePart_intCast_of_squarefree hn]

namespace IsConicFieldOf

variable [NumberField F] {a b : ℤ} {x y z : ℚ}

/-- **Odd primes dividing `a`.** Let `a`, `b` be squarefree integers and `p` an odd prime dividing
`a` but not `b`. Then every conic field of `(a, b)` is unramified over `ℚ(√(ab))` at `p`. -/
theorem isUnramifiedOverQuadAt_of_dvd (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a)
    (hb : Squarefree b) (hp2 : p ≠ 2) (hpa : (p : ℤ) ∣ a) (hpb : ¬(p : ℤ) ∣ b) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p := by
  have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne_zero
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne_zero
  have hpa' := (odd_padicValRat_iff_dvd ha).mpr hpa
  have hpb' := Int.not_odd_iff_even.mp ((odd_padicValRat_iff_dvd hb).not.mpr hpb)
  rw [isUnramifiedOverQuadAt_squarefreePart_iff hp2 (mul_ne_zero ha0 hb0),
    ite_eq_left (by rw [padicValRat.mul ha0 hb0]; exact hpa'.add_even hpb')]
  exact h.ramificationIdxIn_eq_two hp2 hpa' hpb' hb0

/-- **Odd twists.** Let `a ≠ 1` and `b` be squarefree integers and `p` an odd prime dividing neither
of them. Let `F` be a conic field of `(a, b)` at `(x, y, z)`, and `F'` one at the twist
`(p* x, p* y, p* z)`, where `p* = ±p ≡ 1 mod 4`. Then exactly one of `F`, `F'` is unramified over
`ℚ(√(ab))` at `p`. -/
theorem isUnramifiedOverQuadAt_iff_not_twist_oddPrimeDiscriminant
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b) (ha1 : a ≠ 1)
    (hp2 : p ≠ 2) (hpa : ¬(p : ℤ) ∣ a) (hpb : ¬(p : ℤ) ∣ b) {F' : Type*} [Field F']
    [NumberField F']
    (h' : IsConicFieldOf (a : ℚ) b (Multiquadratic.oddPrimeDiscriminant p * x)
      (Multiquadratic.oddPrimeDiscriminant p * y) (Multiquadratic.oddPrimeDiscriminant p * z) F') :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p ↔
      ¬IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F' p := by
  have hodd : ¬Even (padicValRat p (Multiquadratic.oddPrimeDiscriminant p : ℚ)) := by
    rw [Int.not_even_iff_odd, odd_padicValRat_iff_dvd
      (Multiquadratic.squarefree_oddPrimeDiscriminant_iff.mpr hp.out.squarefree)]
    simp
  have key := h.isUnramifiedOverQuadAt_twist_iff hp2
    (Int.not_odd_iff_even.mp ((odd_padicValRat_iff_dvd ha).not.mpr hpa))
    (Int.not_odd_iff_even.mp ((odd_padicValRat_iff_dvd hb).not.mpr hpb))
    (ha.isSquare_intCast_rat_iff_eq_one.not.mpr ha1) (Int.cast_ne_zero.mpr hb.ne_zero)
    (Int.cast_ne_zero.mpr (Multiquadratic.oddPrimeDiscriminant_ne_zero.mpr hp.out.ne_zero)) h'
  tauto

end IsConicFieldOf

end TauCeti
