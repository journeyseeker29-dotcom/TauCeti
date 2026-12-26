/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Radical.Basic
public import TauCeti.FieldTheory.Finite.Frobenius
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.ProdXSubC
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Berlekamp's algorithm

Let `K` be a finite field with `q` elements and `f` a polynomial over `K`. Berlekamp's method
finds the factors of `f` from the fixed points of the Frobenius `x ↦ x ^ q` of `K[X] ⧸ (f)`. These
form a `K`-subalgebra, the *Berlekamp subalgebra*, which is Tau Ceti's
`TauCeti.FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1`. This file proves the theorems on
which the method rests.

* **Berlekamp's identity.** Since `∏_{c ∈ K} (h - c) = h ^ q - h` and the factors `h - c` are
  pairwise coprime, every divisor `f` of `h ^ q - h` is, up to normalization, the product of its
  gcds with the `h - c`; for monic `f` the two are equal. So the class of any `h` in the Berlekamp
  subalgebra splits `f`. Though not stated here, the splitting is proper when `1 ≤ deg h < deg f`.
* **The structure of the Berlekamp subalgebra.** The class of `h` lies in it exactly when `h` is
  congruent to a constant modulo every prime power dividing `f`. By the Chinese remainder theorem
  these constants can be prescribed freely at the distinct monic irreducible factors of `f`, so for
  `f ≠ 0` the dimension of the subalgebra is the number `r` of these factors. Here these factors
  are `UniqueFactorizationMonoid.primeFactors f`.
* **The Petr–Berlekamp matrix** `Q` is the matrix of the Frobenius in the basis
  `1, x, …, x ^ (n - 1)` of `K[X] ⧸ (f)`, for monic `f` of degree `n`. The kernel of `Q - 1` is
  the Berlekamp subalgebra, so `Q - 1` has rank `n - r`: a monic squarefree `f` of positive degree
  is irreducible exactly when this rank is `n - 1`.
* **Separation.** Any basis of the Berlekamp subalgebra contains, for any two distinct monic
  irreducible factors of `f`, an element congruent to different constants modulo the two factors.
  An informal consequence, not stated here, is that taking gcds of `f` with the translates of the
  basis elements separates all the irreducible factors.

## Main definitions

* `Polynomial.berlekampMatrix f hf`: the Petr–Berlekamp matrix of a monic `f`.

## Main results

* `Polynomial.prod_gcd_sub_C_eq_normalize` and `Polynomial.prod_gcd_sub_C_eq`: Berlekamp's
  identity `∏_{c ∈ K} gcd f (h - c) = f` for `f ∣ h ^ q - h`, monic or up to normalization.
* `Polynomial.pow_dvd_pow_card_sub_self_iff`: a prime power `g ^ e` divides `h ^ q - h` exactly
  when it divides some `h - c`.
* `Polynomial.mk_mem_frobeniusFixedSubalgebra_iff_dvd` and
  `Polynomial.mk_mem_frobeniusFixedSubalgebra_iff`: the class of `h` lies in the Berlekamp
  subalgebra exactly when `f ∣ h ^ q - h`, that is, when `h` is congruent to a constant modulo
  every prime power dividing `f`.
* `Polynomial.exists_mk_mem_frobeniusFixedSubalgebra`: the constants of an element of the
  Berlekamp subalgebra at the distinct monic irreducible factors of `f` can be prescribed.
* `Polynomial.finrank_frobeniusFixedSubalgebra_adjoinRoot`: for `f ≠ 0` the Berlekamp subalgebra
  has dimension the number of distinct monic irreducible factors of `f`.
* `Polynomial.berlekampMatrix_def`: `Q` is the matrix of the Frobenius in the power basis.
* `Polynomial.berlekampMatrix_apply`: the column `j` of `Q` holds the coefficients of
  `X ^ (j q) mod f`.
* `Polynomial.berlekampMatrix_sub_one_mulVec_eq_zero_iff`: the null vectors of `Q - 1` are the
  coefficient vectors of the elements of the Berlekamp subalgebra.
* `Polynomial.rank_berlekampMatrix_sub_one_add_card`: `rank (Q - 1) + r = deg f`.
* `Polynomial.irreducible_iff_rank_berlekampMatrix_sub_one`: Berlekamp's irreducibility test for
  monic squarefree `f` of positive degree.
* `Polynomial.exists_basis_separates`: a basis of the Berlekamp subalgebra separates
  any two distinct monic irreducible factors of `f`.

## References

* E. R. Berlekamp, *Factoring polynomials over finite fields*, Bell System Tech. J. 46 (1967),
  1853–1859.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia Math. Appl. 20, Cambridge
  University Press, 1997, Chapter 4, §1: Theorem 4.1 and pp. 149–151.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, §14.8.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Cambridge
  University Press, 2009, §20.5.
-/

public section

noncomputable section

open UniqueFactorizationMonoid TauCeti.FiniteField

open scoped Matrix

namespace Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ### Berlekamp's identity -/

/-- **Berlekamp's identity**, up to normalization: if `f ∣ h ^ q - h`, then the product of the gcds
of `f` with the translates `h - c`, `c ∈ K`, is the monic associate of `f`. -/
theorem prod_gcd_sub_C_eq_normalize {f h : K[X]} (hfh : f ∣ h ^ Fintype.card K - h) :
    ∏ c : K, gcd f (h - C c) = normalize f := by
  -- The gcd of `f` with a product divides the product of the gcds.
  have hgcd (s : Finset K) : gcd f (∏ c ∈ s, (h - C c)) ∣ ∏ c ∈ s, gcd f (h - C c) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (gcd_mul_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_left _ ih)
  have h₁ : f ∣ ∏ c : K, gcd f (h - C c) :=
    (dvd_gcd dvd_rfl (by rwa [prod_sub_C_eq_pow_card_sub])).trans (hgcd Finset.univ)
  -- The gcds divide `f` and the pairwise coprime translates `h - c`.
  have h₂ : ∏ c : K, gcd f (h - C c) ∣ f :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ ((isCoprime_sub_C_of_isUnit_sub h (sub_ne_zero.2 hab).isUnit
        ).of_isCoprime_of_dvd_left (gcd_dvd_right _ _)).of_isCoprime_of_dvd_right
          (gcd_dvd_right _ _))
      fun _ _ ↦ gcd_dvd_left _ _
  rw [← normalize_eq_normalize h₂ h₁]
  exact (Finset.prod_induction _ (fun x ↦ normalize x = x)
    (fun a b ha hb ↦ by rw [normalize_mul, ha, hb]) normalize_one fun _ _ ↦ normalize_gcd _ _).symm

/-- **Berlekamp's identity**: if `f` is monic and `f ∣ h ^ q - h`, then
`f = ∏_{c ∈ K} gcd f (h - c)`. -/
theorem prod_gcd_sub_C_eq {f h : K[X]} (hf : f.Monic) (hfh : f ∣ h ^ Fintype.card K - h) :
    ∏ c : K, gcd f (h - C c) = f := by
  rw [prod_gcd_sub_C_eq_normalize hfh, hf.normalize_eq_self]

/-! ### The local factors -/

/-- For `g` irreducible and `e ≠ 0`, the ring `K[X] ⧸ (g ^ e)` is local. -/
private theorem isLocalRing_adjoinRoot_pow {F : Type*} [Field F] {g : F[X]} (hg : Irreducible g)
    {e : ℕ} (he : e ≠ 0) : IsLocalRing (AdjoinRoot (g ^ e)) := by
  have : (Ideal.span {g}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hg
  have h := Ideal.isLocalRing_quotient_pow (Ideal.span {g}) he
  rw [Ideal.span_singleton_pow] at h
  -- `AdjoinRoot (g ^ e)` is `F[X] ⧸ Ideal.span {g ^ e}` by definition.
  exact h

omit [DecidableEq K] in
/-- A power `g ^ e` of an irreducible polynomial divides `h ^ q - h` exactly when it divides a
translate `h - c` by a constant. -/
theorem pow_dvd_pow_card_sub_self_iff {g : K[X]} (hg : Irreducible g) (e : ℕ) (h : K[X]) :
    g ^ e ∣ h ^ Fintype.card K - h ↔ ∃ c : K, g ^ e ∣ h - C c := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  -- The spectrum of the local ring `K[X] ⧸ (g ^ e)` is connected, so its fixed points are constant.
  have := isLocalRing_adjoinRoot_pow hg he
  simp_rw [← AdjoinRoot.mk_eq_mk, map_pow, pow_card_eq_self_iff_mem_range_algebraMap,
    Set.mem_range, AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C, eq_comm]

/-! ### The Berlekamp subalgebra -/

omit [DecidableEq K] in
/-- The class of `h` in `K[X] ⧸ (f)` is fixed by the Frobenius exactly when `f ∣ h ^ q - h`. -/
theorem mk_mem_frobeniusFixedSubalgebra_iff_dvd (f h : K[X]) :
    AdjoinRoot.mk f h ∈ frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ↔
      f ∣ h ^ Fintype.card K - h := by
  rw [mem_frobeniusFixedSubalgebra, pow_one, Nat.card_eq_fintype_card, ← map_pow,
    AdjoinRoot.mk_eq_mk]

omit [DecidableEq K] in
/-- **The Berlekamp subalgebra.** The class of `h` in `K[X] ⧸ (f)` is fixed by the Frobenius
exactly when for every irreducible `g` and every `e` with `g ^ e ∣ f` there is a constant `c` with
`g ^ e ∣ h - c`. For `f = 0` this says that `h` is a constant. -/
theorem mk_mem_frobeniusFixedSubalgebra_iff (f h : K[X]) :
    AdjoinRoot.mk f h ∈ frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ↔
      ∀ g : K[X], Irreducible g → ∀ e : ℕ, g ^ e ∣ f → ∃ c : K, g ^ e ∣ h - C c := by
  rw [mk_mem_frobeniusFixedSubalgebra_iff_dvd]
  refine ⟨fun hf g hg e hge ↦ (pow_dvd_pow_card_sub_self_iff hg e h).1 (hge.trans hf),
    fun H ↦ ?_⟩
  replace H (g : K[X]) (hg : Irreducible g) (e : ℕ) (hge : g ^ e ∣ f) :
      g ^ e ∣ h ^ Fintype.card K - h :=
    (pow_dvd_pow_card_sub_self_iff hg e h).2 (H g hg e hge)
  -- A polynomial divisible by every prime power dividing `f` is divisible by `f`.
  induction f using induction_on_coprime with
  | h0 =>
    -- `X ^ (deg + 1)` divides `h ^ q - h`, which is therefore `0`.
    have hX := H X irreducible_X ((h ^ Fintype.card K - h).natDegree + 1) (dvd_zero _)
    rw [eq_zero_of_dvd_of_natDegree_lt hX (by rw [natDegree_X_pow]; omega)]
  | h1 hu => exact hu.dvd
  | hpr i hp => exact H _ hp.irreducible i dvd_rfl
  | hcp hxy hx hy =>
    exact hxy.mul_dvd (hx fun g hg e hge ↦ H g hg e (hge.trans (dvd_mul_right _ _)))
      (hy fun g hg e hge ↦ H g hg e (hge.trans (dvd_mul_left _ _)))

/-- The Chinese remainder decomposition of `K[X] ⧸ (f)` along the prime powers exactly
dividing `f`. -/
private def equivPiPrimePowers {f : K[X]} (hf : f ≠ 0) :
    AdjoinRoot f ≃ₐ[K]
      ∀ g : primeFactors f, AdjoinRoot ((g : K[X]) ^ (normalizedFactors f).count (g : K[X])) :=
  AdjoinRoot.equivPiOfPairwiseCoprime (pairwise_isCoprime_pow_count_primeFactors f)
    (associated_prod_pow_count_primeFactors hf)

omit [Fintype K] in
/-- The Chinese remainder decomposition reduces a polynomial modulo each prime power. -/
private theorem equivPiPrimePowers_mk {f : K[X]} (hf : f ≠ 0) (h : K[X]) (g : primeFactors f) :
    equivPiPrimePowers hf (AdjoinRoot.mk f h) g = AdjoinRoot.mk _ h := by
  rw [equivPiPrimePowers, AdjoinRoot.equivPiOfPairwiseCoprime_mk]

/-- **Prescribing the constants.** For any choice of constants `c g` at the distinct monic
irreducible factors `g` of `f`, there is an `h` whose class lies in the Berlekamp subalgebra and
which is congruent to `c g` modulo the power of `g` exactly dividing `f`, for every `g`. -/
theorem exists_mk_mem_frobeniusFixedSubalgebra (f : K[X]) (c : primeFactors f → K) :
    ∃ h : K[X], AdjoinRoot.mk f h ∈ frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ∧
      ∀ g : primeFactors f, (g : K[X]) ^ (normalizedFactors f).count (g : K[X]) ∣ h - C (c g) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by rw [map_zero]; exact zero_mem _, fun g ↦ absurd g.property (by simp)⟩
  obtain ⟨x, hx⟩ := (equivPiPrimePowers hf).surjective fun g ↦ algebraMap K _ (c g)
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨h, ?_, fun g ↦ ?_⟩
  · -- The family of constants is fixed by the Frobenius.
    rw [mem_frobeniusFixedSubalgebra, pow_one, Nat.card_eq_fintype_card,
      ← (equivPiPrimePowers hf).injective.eq_iff, map_pow, hx]
    ext g
    rw [Pi.pow_apply, ← map_pow, FiniteField.pow_card]
  · have hg := congrFun hx g
    rw [equivPiPrimePowers_mk] at hg
    rw [← AdjoinRoot.mk_eq_mk, hg, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

omit [DecidableEq K] in
/-- In `K[X] ⧸ (g ^ e)`, for `g` irreducible and `e ≠ 0`, the fixed points of `x ↦ x ^ q` are
the `q` constants. -/
private theorem natCard_pow_card_eq_self_adjoinRoot_pow {g : K[X]} (hg : Irreducible g) {e : ℕ}
    (he : e ≠ 0) :
    Nat.card {z : AdjoinRoot (g ^ e) // z ^ Fintype.card K = z} = Fintype.card K := by
  have := isLocalRing_adjoinRoot_pow hg he
  simp_rw [pow_card_eq_self_iff_mem_range_algebraMap]
  exact (Nat.card_range_of_injective (algebraMap K (AdjoinRoot (g ^ e))).injective).trans
    Nat.card_eq_fintype_card

/-- **The dimension of the Berlekamp subalgebra.** For `f ≠ 0`, the subalgebra of `K[X] ⧸ (f)`
fixed by the Frobenius has dimension the number of distinct monic irreducible factors of `f`. -/
theorem finrank_frobeniusFixedSubalgebra_adjoinRoot {f : K[X]} (hf : f ≠ 0) :
    Module.finrank K (frobeniusFixedSubalgebra K (AdjoinRoot f) 1) = (primeFactors f).card := by
  let R (g : primeFactors f) := AdjoinRoot ((g : K[X]) ^ (normalizedFactors f).count (g : K[X]))
  let e : AdjoinRoot f ≃ₐ[K] ∀ g, R g := equivPiPrimePowers hf
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite K
  let _ : Fintype (frobeniusFixedSubalgebra K (AdjoinRoot f) 1) := Fintype.ofFinite _
  -- The fixed points correspond to the families of fixed points of the local factors.
  have hcard : Nat.card (frobeniusFixedSubalgebra K (AdjoinRoot f) 1) =
      Fintype.card K ^ (primeFactors f).card := by
    calc Nat.card (frobeniusFixedSubalgebra K (AdjoinRoot f) 1)
        = Nat.card {x : AdjoinRoot f // x ^ Fintype.card K = x} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
            rw [mem_frobeniusFixedSubalgebra, pow_one, Nat.card_eq_fintype_card])
      _ = Nat.card {y : ∀ g, R g // ∀ g, y g ^ Fintype.card K = y g} :=
          Nat.card_congr (e.toEquiv.subtypeEquiv fun x ↦ by
            rw [← funext_iff, ← Pi.pow_def, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
              ← map_pow, e.injective.eq_iff])
      _ = ∏ g : primeFactors f, Nat.card {z : R g // z ^ Fintype.card K = z} := by
          rw [← Nat.card_pi]
          exact Nat.card_congr
            (Equiv.subtypePiEquivPi (p := fun _ z ↦ z ^ Fintype.card K = z))
      _ = Fintype.card K ^ (primeFactors f).card := by
          rw [Finset.prod_congr rfl fun g _ ↦ natCard_pow_card_eq_self_adjoinRoot_pow
              (irreducible_of_normalized_factor _ (mem_primeFactors.1 g.property))
              (Multiset.count_ne_zero.2 (mem_primeFactors.1 g.property)),
            Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)] at hcard
  exact Nat.pow_right_injective Fintype.one_lt_card hcard

/-! ### The Petr–Berlekamp matrix -/

omit [DecidableEq K] in
/-- The **Petr–Berlekamp matrix** of a monic `f` of degree `n`: the matrix of the Frobenius
`x ↦ x ^ q` of `K[X] ⧸ (f)` in the basis `1, x, …, x ^ (n - 1)`. -/
def berlekampMatrix (f : K[X]) (hf : f.Monic) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
    (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap

omit [DecidableEq K] in
/-- The Petr–Berlekamp matrix is the matrix of the Frobenius in the power basis of `K[X] ⧸ (f)`. -/
theorem berlekampMatrix_def (f : K[X]) (hf : f.Monic) :
    berlekampMatrix f hf =
      LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
        (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap :=
  (rfl)

omit [DecidableEq K] in
/-- The column `j` of the Petr–Berlekamp matrix holds the coefficients of the remainder of
`X ^ (j q)` modulo `f`. -/
theorem berlekampMatrix_apply {f : K[X]} (hf : f.Monic) (i j : Fin f.natDegree) :
    berlekampMatrix f hf i j = (X ^ ((j : ℕ) * Fintype.card K) %ₘ f).coeff i := by
  -- The rows and columns are indexed by `Fin (AdjoinRoot.powerBasis' hf).dim`, which is
  -- `Fin f.natDegree` by definition, so the entry is unfolded with `Eq.trans` rather than `rw`.
  refine (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_
  simp only [AlgHom.toLinearMap_apply, FiniteField.coe_frobeniusAlgHom, PowerBasis.coe_basis,
    AdjoinRoot.powerBasis'_gen, ← pow_mul, ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hf _ i).trans
    (by rw [AdjoinRoot.modByMonicHom_mk])

omit [DecidableEq K] in
/-- **The kernel of `Q - 1` is the Berlekamp subalgebra.** For the Petr–Berlekamp matrix `Q` of a
monic `f`, a vector `v` satisfies `(Q - 1) v = 0` exactly when the class of `∑ i, v i * X ^ i` in
`K[X] ⧸ (f)` is fixed by the Frobenius. -/
theorem berlekampMatrix_sub_one_mulVec_eq_zero_iff {f : K[X]} (hf : f.Monic)
    (v : Fin f.natDegree → K) :
    (berlekampMatrix f hf - 1) *ᵥ v = 0 ↔
      AdjoinRoot.mk f (∑ i, C (v i) * X ^ (i : ℕ)) ∈
        frobeniusFixedSubalgebra K (AdjoinRoot f) 1 := by
  -- The index types `Fin (AdjoinRoot.powerBasis' hf).dim` and `Fin f.natDegree` agree by
  -- definition; `b` is the power basis indexed by the latter.
  let b : Module.Basis (Fin f.natDegree) K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  have hQ : berlekampMatrix f hf =
      LinearMap.toMatrix b b (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap :=
    berlekampMatrix_def f hf
  have hv : AdjoinRoot.mk f (∑ i, C (v i) * X ^ (i : ℕ)) = b.equivFun.symm v := by
    have hb (i : Fin f.natDegree) : b i = AdjoinRoot.root f ^ (i : ℕ) :=
      (AdjoinRoot.powerBasis' hf).basis_eq_pow i
    simp [b.equivFun_symm_apply, hb, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  have hrepr : ⇑(b.repr (b.equivFun.symm v)) = v := b.equivFun.apply_symm_apply v
  rw [hv, mem_frobeniusFixedSubalgebra, pow_one, Nat.card_eq_fintype_card, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero, ← b.equivFun.injective.eq_iff, LinearEquiv.apply_symm_apply,
    hQ]
  nth_rw 1 [← hrepr]
  rw [LinearMap.toMatrix_mulVec_repr]
  -- `b.equivFun` is the coercion of `b.repr`, and the Frobenius is `x ↦ x ^ q`, by definition.
  rfl

/-- **The rank of the Petr–Berlekamp matrix.** For a monic `f`, the rank of `Q - 1` plus the
number of distinct monic irreducible factors of `f` is the degree of `f`. -/
theorem rank_berlekampMatrix_sub_one_add_card {f : K[X]} (hf : f.Monic) :
    (berlekampMatrix f hf - 1).rank + (primeFactors f).card = f.natDegree := by
  set b := (AdjoinRoot.powerBasis' hf).basis
  set φ := (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap - LinearMap.id
  have hQ : berlekampMatrix f hf - 1 = LinearMap.toMatrix b b φ := by
    rw [map_sub, LinearMap.toMatrix_id, berlekampMatrix_def]
    -- Only the index types `Fin f.natDegree` and `Fin (AdjoinRoot.powerBasis' hf).dim` differ.
    rfl
  have hker : LinearMap.ker φ =
      Subalgebra.toSubmodule (frobeniusFixedSubalgebra K (AdjoinRoot f) 1) := by
    ext x
    simp [φ, sub_eq_zero, Nat.card_eq_fintype_card]
  -- As in `berlekampMatrix_apply`, the index types agree only by definition.
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
  have hrank : (berlekampMatrix f hf - 1).rank = Module.finrank K (LinearMap.range φ) := by
    rw [← Matrix.toLin_toMatrix b b φ, ← Matrix.rank_eq_finrank_range_toLin]
    exact congrArg Matrix.rank hQ
  rw [hrank, ← finrank_frobeniusFixedSubalgebra_adjoinRoot hf.ne_zero,
    ← Subalgebra.finrank_toSubmodule, ← hker, LinearMap.finrank_range_add_finrank_ker,
    (AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim]

omit [DecidableEq K] in
/-- **Berlekamp's irreducibility test.** A monic squarefree polynomial `f` of degree `n ≥ 1` is
irreducible exactly when `Q - 1` has rank `n - 1`. -/
theorem irreducible_iff_rank_berlekampMatrix_sub_one {f : K[X]} (hf : f.Monic)
    (hsq : Squarefree f) (hdeg : 0 < f.natDegree) :
    Irreducible f ↔ (berlekampMatrix f hf - 1).rank = f.natDegree - 1 := by
  classical
  have hrank := rank_berlekampMatrix_sub_one_add_card hf
  rw [← card_normalizedFactors_eq_one_iff,
    ← Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).1 hsq),
    toFinset_normalizedFactors]
  omega

/-! ### Separation of the factors -/

/-- **A basis of the Berlekamp subalgebra separates the factors.** For any basis of the subalgebra
of `K[X] ⧸ (f)` fixed by the Frobenius and any two distinct monic irreducible factors `g₁ ≠ g₂`
of `f`, some basis element is represented by polynomials congruent to different constants
modulo `g₁` and modulo `g₂`. -/
theorem exists_basis_separates {f : K[X]} {ι : Type*}
    (b : Module.Basis ι K (frobeniusFixedSubalgebra K (AdjoinRoot f) 1))
    {g₁ g₂ : K[X]} (hg₁ : g₁ ∈ primeFactors f) (hg₂ : g₂ ∈ primeFactors f) (hne : g₁ ≠ g₂) :
    ∃ j : ι, ∀ h : K[X], AdjoinRoot.mk f h = (b j : AdjoinRoot f) →
      ∃ c₁ c₂ : K, c₁ ≠ c₂ ∧ g₁ ∣ h - C c₁ ∧ g₂ ∣ h - C c₂ := by
  have hi₁ := irreducible_of_normalized_factor _ (mem_primeFactors.1 hg₁)
  have hi₂ := irreducible_of_normalized_factor _ (mem_primeFactors.1 hg₂)
  have hd₁ := dvd_of_mem_normalizedFactors (mem_primeFactors.1 hg₁)
  have hd₂ := dvd_of_mem_normalizedFactors (mem_primeFactors.1 hg₂)
  have hcop : IsCoprime g₁ g₂ := (pairwise_primeFactors_isRelPrime hg₁ hg₂ hne).isCoprime
  -- The elements whose constants at `g₁` and `g₂` agree are those whose image in
  -- `K[X] ⧸ (g₁ g₂)` is a constant.
  let ρ : AdjoinRoot f →ₐ[K] K[X] ⧸ Ideal.span {g₁ * g₂} :=
    Ideal.Quotient.factorₐ K (Ideal.span_singleton_le_span_singleton.2 (hcop.mul_dvd hd₁ hd₂))
  let W : Subalgebra K (AdjoinRoot f) := (⊥ : Subalgebra K (K[X] ⧸ Ideal.span {g₁ * g₂})).comap ρ
  have hW {h : K[X]} : AdjoinRoot.mk f h ∈ W ↔ ∃ c : K, g₁ * g₂ ∣ h - C c := by
    -- `AdjoinRoot.mk f` is `Ideal.Quotient.mk (Ideal.span {f})` by definition.
    have hρ : ρ (AdjoinRoot.mk f h) = Ideal.Quotient.mk _ h := rfl
    simp only [W, Subalgebra.mem_comap, Algebra.mem_bot, Set.mem_range, hρ,
      ← Ideal.Quotient.mk_algebraMap, algebraMap_eq, eq_comm (b := Ideal.Quotient.mk _ h),
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
  -- An element with constants `0` at `g₁` and `1` at `g₂` is not in `W`.
  obtain ⟨h₀, hh₀, hdvd⟩ := exists_mk_mem_frobeniusFixedSubalgebra f
    fun g ↦ if (g : K[X]) = g₁ then 0 else 1
  have hk (g : K[X]) (hg : g ∈ primeFactors f) :
      g ∣ h₀ - C (if g = g₁ then 0 else 1) :=
    (dvd_pow_self g (Multiset.count_ne_zero.2 (mem_primeFactors.1 hg))).trans (hdvd ⟨g, hg⟩)
  have hsep : AdjoinRoot.mk f h₀ ∉ W := fun hmem ↦ by
    obtain ⟨c, hc⟩ := hW.1 hmem
    have h₁ := dvd_sub (hk g₁ hg₁) ((dvd_mul_right _ _).trans hc)
    have h₂ := dvd_sub (hk g₂ hg₂) ((dvd_mul_left _ _).trans hc)
    simp only [↓reduceIte, hne.symm, sub_sub_sub_cancel_left, ← C_sub, sub_zero] at h₁ h₂
    rcases eq_or_ne c 0 with rfl | hc0
    · exact hi₂.not_isUnit (isUnit_of_dvd_unit (by simpa using h₂) isUnit_one)
    · exact hi₁.not_isUnit (isUnit_of_dvd_unit h₁ (isUnit_C.2 hc0.isUnit))
  -- If every basis element were in `W`, the whole subalgebra would be.
  obtain ⟨j, hj⟩ : ∃ j, (b j : AdjoinRoot f) ∉ W := by
    by_contra! hall
    have htop : ⊤ ≤ (Subalgebra.toSubmodule W).comap
        (frobeniusFixedSubalgebra K (AdjoinRoot f) 1).val.toLinearMap := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simpa using hall j
    have hmem := htop (Submodule.mem_top (x := ⟨_, hh₀⟩))
    exact hsep (by simpa using hmem)
  refine ⟨j, fun h hh ↦ ?_⟩
  have hB := (mk_mem_frobeniusFixedSubalgebra_iff f h).1 (hh ▸ (b j).property)
  obtain ⟨c₁, hc₁⟩ := hB g₁ hi₁ 1 ((pow_one g₁).symm ▸ hd₁)
  obtain ⟨c₂, hc₂⟩ := hB g₂ hi₂ 1 ((pow_one g₂).symm ▸ hd₂)
  rw [pow_one] at hc₁ hc₂
  refine ⟨c₁, c₂, fun h12 ↦ hj ?_, hc₁, hc₂⟩
  rw [← hh, hW]
  exact ⟨c₁, hcop.mul_dvd hc₁ (h12 ▸ hc₂)⟩

end Polynomial
