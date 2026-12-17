# Roadmap README, MobiusFunctionsOfLattices section 6.1 and 6.2

### 6.1 The R-labeling theorem

If `λ` is an R-labelling and `S ⊆ [n − 1]`, then `β(S)` is the number of maximal chains whose
label word has descent set `S`.

*Route.* ([EC1, Thm. 3.14.2].) Let `T = {a₁ < ⋯ < a_r} ⊆ [n − 1]`. Given a chain
`u₁ < ⋯ < u_r` with ranks `a₁, …, a_r`, put `u₀ = 0̂`, `u_(r+1) = 1̂`, and join the unique
increasing saturated chains of the intervals `[u_(j−1), u_j]`: the result is a maximal chain
whose label word can descend only at the positions `a_j`, so its descent set lies in `T`.
Conversely, a maximal chain whose descent set lies in `T` restricts on the ranks in `T` to a chain
with rank set `T`, and between consecutive positions its labels weakly increase, so each segment
is the unique increasing chain of its interval. These maps are inverse, so `α(T)` is the number
of maximal chains with descent set contained in `T`. Descent sets lie in `[n − 1]`, so
`α(T) = ∑_{U ⊆ T} γ(U)`, where `γ(U)` is the number of maximal chains with descent set `U`.
Substituting in the definition of `β` and exchanging the sums,
`β(S) = ∑_{U ⊆ S} γ(U) ∑_{U ⊆ T ⊆ S} (−1)^(#(S \ T))`, and the inner sum is `1` if `U = S` and
`0` otherwise (`Finset.sum_powerset_neg_one_pow_card`, applied to the subsets of `S \ U`).

*Needs:* EulerianPosetsAndCdIndex 3.1 (`flagF`, `flagH`, copied); Mathlib
`Finset.sum_powerset_neg_one_pow_card`, `Finset.sum_comm`.

**Checks.**

- The subsets of `{1, 2, 3}`, labelled by the added element: `α(∅) = 1`, `α({1}) = 3`, so
  `β({1}) = 2`, and the maximal chains correspond to the permutations of `{1, 2, 3}`, of which
  `213` and `312` have descent set `{1}`.
- Hypothesis: the constant labelling of the subsets of a two-element set is not an R-labelling
  (both maximal chains weakly increase). There `β({1}) = α({1}) − α(∅) = 1`, while no maximal
  chain has a descent.


### 6.2 Chains with decreasing labels

If `λ` is an R-labelling, then `(−1)^n μ(0̂, 1̂)` is the number of maximal chains whose label word
has descent set `[n − 1]`; for `n ≥ 1` these are the maximal chains with strictly decreasing
labels.

*Route.* (Proved here, after [EC1, (3.54)].) For `n = 0`, `0̂ = 1̂`, both sides are `1`: the one
maximal chain has the empty word, with empty descent set `[n − 1] = ∅`. Let `n ≥ 1`.
EulerianPosetsAndCdIndex 1.1 (`eval_zetaPoly`) at `m = 1` gives
`μ_ℚ(0̂, 1̂) = Z(0̂, 1̂; −1) = ∑_k c_k(0̂, 1̂) ((−1) choose k)`, where `c_k` counts chains of length
`k` from `0̂` to `1̂`; here `μ_ℚ` is the rational Möbius function, and `μ_ℚ = μ` because the
integer values satisfy Mathlib's defining recurrence (`IncidenceAlgebra.mu_apply`) in `ℚ` too.
Evaluating `(X choose k)` at `−1` gives `(−1)^k`: `k! (X choose k)` is the falling factorial
`X (X − 1) ⋯ (X − k + 1)` (`Ring.descPochhammer_eq_factorial_smul_choose`), whose value at `−1`
is `(−1)^k k!`. A chain from `0̂` to `1̂` of length `k ≥ 1` is `C ∪ {0̂, 1̂}` for a chain `C` with
`k − 1` elements and rank set in `[n − 1]`, and `c_0(0̂, 1̂) = 0`; so
`μ(0̂, 1̂) = ∑_{T ⊆ [n−1]} (−1)^(#T + 1) α(T)`, and
`(−1)^n μ(0̂, 1̂) = ∑_T (−1)^(n − 1 − #T) α(T) = β([n − 1])`. Now apply 6.1 with `S = [n − 1]`.

*Needs:* 6.1; EulerianPosetsAndCdIndex 1.1 (`eval_zetaPoly`, `zetaPoly`, `numChains`);
Mathlib `IncidenceAlgebra.mu_apply`, `Ring.descPochhammer_eq_factorial_smul_choose`.

**Checks.**

- The subsets of an `n`-set labelled by the added element: the only decreasing maximal chain adds
  `n, n − 1, …, 1`, and `(−1)^n μ(∅, X) = 1`.
- The three-element chain, labelled `1, 2`: no decreasing maximal chain, and
  `(−1)^2 μ(0̂, 1̂) = 0`.
- Hypothesis: for the constant labelling of 6.1, `(−1)^2 μ(0̂, 1̂) = 1`, but no maximal chain has
  descent set `{1}`.


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib

/-!
# Möbius functions of lattices: target signatures

The roadmap is `README.md`; this file is not the roadmap. It gives suggested Lean forms of the
roadmap's theorems against the pinned Mathlib and Tau Ceti, each with `sorry`. The headline
theorems are Rota's sign theorem for upper semimodular lattices (`mu_sign`), the Möbius
functions of the lattice of subspaces of a vector space over a finite field (`mu_Icc_submodule`), of
the lattice of set partitions (`mu_setoid`) and of a distributive lattice (`mu_distribLattice`),
the theorem on R-labelings (`flagH_eq_numChainsWithDescents`) with its count of chains with
strictly decreasing labels (`neg_one_pow_mul_mu_eq_numChainsWithDescents`), and the flag h-vector
of the lattice of lower sets of a finite poset (`flagH_lowerSet`). Möbius functions are Mathlib's
`IncidenceAlgebra.mu` with integer values.
-/

namespace TauCetiRoadmap.MobiusFunctionsOfLattices

open Finset IncidenceAlgebra

section Intervals

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [LocallyFiniteOrder α]
  [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]

/-- 1.1 Order-isomorphic intervals have the same Möbius value: an order isomorphism
`[a, b] ≃o [c, d]` gives `μ(a, b) = μ(c, d)`. -/
theorem mu_eq_of_orderIso_Icc {a b : α} {c d : β} (e : Set.Icc a b ≃o Set.Icc c d) :
    mu ℤ a b = mu ℤ c d := by
  sorry

end Intervals

/-- 1.2 The Möbius function of a finite product of locally finite posets is the product of the
Möbius functions of the factors. -/
theorem mu_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, LocallyFiniteOrder (P i)] [∀ i, DecidableEq (P i)]
    (x y : ∀ i, P i) :
    mu ℤ x y = ∏ i, mu ℤ (x i) (y i) := by
  sorry

/-- 2.1 A locally finite lattice in which `a ⊔ b` covers `a` and `b` whenever `a` and `b` both
cover `a ⊓ b` is upper semimodular in Mathlib's sense: `a ⊓ b ⋖ a` implies `b ⋖ a ⊔ b`. -/
theorem isUpperModularLattice_of_locallyFinite (L : Type*) [Lattice L] [LocallyFiniteOrder L]
    [IsWeakUpperModularLattice L] : IsUpperModularLattice L := by
```

# Suggested.lean (lines 109-210)

```lean
  sorry

/-- 6.1 The descent set of a word `w = w₁ ⋯ wₙ`, given as `w : Fin n → ℤ` with `wᵢ = w (i - 1)`:
the positions `i ∈ {1, …, n - 1}` with `wᵢ > wᵢ₊₁`. -/
def descentSet {n : ℕ} (w : Fin n → ℤ) : Finset ℕ :=
  (univ.filter fun k : Fin n => ∃ j : Fin n, j.val + 1 = k.val ∧ w k < w j).image Fin.val

section FlagVectors

variable (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P]

/-- 6.1 (copied verbatim from EulerianPosetsAndCdIndex 3.1) The flag f-vector: `α(S)` is the
number of chains of `P` whose set of ranks is `S`. -/
noncomputable def flagF (S : Finset ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}

/-- 6.1 (copied verbatim from EulerianPosetsAndCdIndex 3.1) The flag h-vector
`β(S) = ∑_{T ⊆ S} (-1)^(#(S \ T)) α(T)`. -/
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ)

/-- 6.1 An R-labeling: a labeling `lab` of the covering pairs by integers such that every interval
`[s, t]` has exactly one saturated chain `s = c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_ℓ = t` whose labels
`lab(c₀, c₁), …, lab(c_(ℓ-1), c_ℓ)` weakly increase. -/
def IsRLabeling (lab : P → P → ℤ) : Prop :=
  ∀ s t : P, s ≤ t → ∃! c : Fin (grade ℕ t - grade ℕ s + 1) → P,
    c 0 = s ∧ c (Fin.last _) = t ∧
      (∀ i : Fin (grade ℕ t - grade ℕ s), c i.castSucc ⋖ c i.succ) ∧
      Monotone fun i : Fin (grade ℕ t - grade ℕ s) => lab (c i.castSucc) (c i.succ)

/-- 6.1 The number of maximal chains `⊥ = c₀ ⋖ c₁ ⋖ ⋯ ⋖ cₙ = ⊤` whose label word
`lab(c₀, c₁) ⋯ lab(c_(n-1), cₙ)` has descent set `S`. -/
noncomputable def numChainsWithDescents (lab : P → P → ℤ) (S : Finset ℕ) : ℕ :=
  Nat.card {c : Fin (grade ℕ (⊤ : P) + 1) → P // c 0 = ⊥ ∧ c (Fin.last _) = ⊤ ∧
    (∀ i : Fin (grade ℕ (⊤ : P)), c i.castSucc ⋖ c i.succ) ∧
    descentSet (fun i : Fin (grade ℕ (⊤ : P)) => lab (c i.castSucc) (c i.succ)) = S}

variable {P}

/-- 6.1 The R-labeling theorem: for an R-labeling and `S ⊆ [n - 1]`, the flag h-vector `β(S)` is the
number of maximal chains whose label word has descent set `S`. -/
theorem flagH_eq_numChainsWithDescents {lab : P → P → ℤ} (hlab : IsRLabeling P lab)
    {S : Finset ℕ} (hS : S ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagH P S = numChainsWithDescents P lab S := by
  sorry

/-- 6.2 For an R-labeling of a poset of rank `n`, `(-1)^n μ(⊥, ⊤)` is the number of maximal
chains with strictly decreasing labels (descent set `[n - 1]`). -/
theorem neg_one_pow_mul_mu_eq_numChainsWithDescents {lab : P → P → ℤ}
    (hlab : IsRLabeling P lab) :
    (-1) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ =
      numChainsWithDescents P lab (Ioo 0 (grade ℕ (⊤ : P))) := by
  sorry

end FlagVectors

/-- 6.3 The lattice of lower sets of a finite poset, graded by cardinality. -/
noncomputable instance instGradeMinOrderLowerSet {Q : Type*} [PartialOrder Q] [Finite Q] :
    GradeMinOrder ℕ (LowerSet Q) where
  grade I := (I : Set Q).ncard
  grade_strictMono I J h := Set.ncard_lt_ncard (LowerSet.coe_ssubset_coe.2 h) (Set.toFinite _)
  covBy_grade {I J} h := by
    obtain ⟨p, hp⟩ := (Set.toFinite ((J : Set Q) \ I)).exists_minimal
      (Set.sdiff_nonempty.2 fun hJI => h.lt.not_ge (LowerSet.coe_subset_coe.1 hJI))
    have hpJ : p ∈ (J : Set Q) := hp.prop.1
    have hpI : p ∉ (I : Set Q) := hp.prop.2
    have hK : I ⊔ LowerSet.Iic p = J := by
      refine eq_of_le_of_not_lt (sup_le h.le ?_) fun hlt => h.2 ?_ hlt
      · intro x hx
        exact J.lower hx hpJ
      · refine lt_of_le_of_ne le_sup_left fun he => hpI ?_
        have : p ∈ ((I ⊔ LowerSet.Iic p : LowerSet Q) : Set Q) := Or.inr (le_refl p)
        rwa [← he] at this
    have hJ : (J : Set Q) = insert p (I : Set Q) := by
      ext x
      constructor
      · intro hx
        rw [← hK] at hx
        rcases hx with hx | hx
        · exact Or.inr hx
        · by_cases hxI : x ∈ (I : Set Q)
          · exact Or.inr hxI
          · exact Or.inl (le_antisymm hx (hp.2 ⟨J.lower hx hpJ, hxI⟩ hx))
      · rintro (rfl | hx)
        · exact hpJ
        · exact h.le hx
    rw [Nat.covBy_iff_add_one_eq, hJ, Set.ncard_insert_of_notMem hpI (Set.toFinite _)]
  isMin_grade {I} h := by
    have : I = ⊥ := le_bot_iff.1 (h bot_le)
    subst this
    simp

/-- 6.3 Let `ω` be a natural labeling of a finite poset `Q` by `1, …, n` (here
`0, …, n - 1`). For `S ⊆ [n - 1]`, the flag h-vector of the lattice of lower sets of `Q` is the
number of linear extensions `f` of `Q` (listings `f 0, …, f (n - 1)` of `Q` in which smaller
elements come first) whose word `ω(f 0) ⋯ ω(f (n - 1))` has descent set `S`. -/
theorem flagH_lowerSet {Q : Type*} [PartialOrder Q] [Fintype Q] [Fintype (LowerSet Q)]
    [DecidableEq (LowerSet Q)] [LocallyFiniteOrder (LowerSet Q)]
    (ω : Q ≃ Fin (Fintype.card Q)) (hω : ∀ x y, x < y → ω x < ω y) {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 (Fintype.card Q)) :
    flagH (LowerSet Q) S = Nat.card {f : Fin (Fintype.card Q) ≃ Q //
```
