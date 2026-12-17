# Roadmap README, MatroidOptimization section 3.5

### 3.5 Independent transversals

Prove `exists_injective_indep_range_iff`: for a matroid `M` on `α` and a family
`t : ι → Finset α` indexed by a finite type, there is an injective `f : ι → α` with `f i ∈ t i`
for all `i` and `M.Indep (Set.range f)` if and only if `s.card ≤ M.eRk (⋃ i ∈ s, t i)` for every
finite set `s` of indices (Schrijver, Exercise 10.26, p. 188, for a matroid on a finite set). The
theorem is Rado's. No finiteness of `M` is assumed.

Route: necessity is immediate. For sufficiency apply 3.2 on `ι × α` to two matroids restricted to
the finite set `G` of pairs `(i, x)` with `x ∈ t i`: the one in which a set is independent when
the projection to `α` is injective on it with independent image in `M`, and the one in which a
set is independent when the projection to `ι` is injective on it. For `A ⊆ G` let `s` be the set
of indices `i` with `(i, x) ∈ A` for all `x ∈ t i`; the first rank of `A` is at least
`M.eRk (⋃ i ∈ s, t i)`, which is at least the number of elements of `s`, and the second rank of
`G \ A` is the number of indices outside `s`.

**Checks.**
- For `M` free on the whole type, `M.eRk` of a finite set is its number of elements, and the
  statement is Hall's theorem in the form of Mathlib's
  `Finset.all_card_le_biUnion_card_iff_existsInjective'`.
- On `{a, b}` with bases `{a}` and `{b}`, the sets `t₁ = {a}`, `t₂ = {b}` satisfy Hall's condition
  and have the transversal `{a, b}`, which is dependent; the union of both sets has rank `1 < 2`.
- An element outside the ground set cannot be chosen: for `t₁ = {c}` with `c ∉ M.E` the rank is
  `0 < 1`.
- For the empty family the empty function serves, and the condition holds.
- The family must be finite. On `ℕ` let the independent sets be the sets that omit at least one
  number; this is the dual of the matroid whose bases are the one-element sets. For `t n = {n}`
  the union of any `k` of the sets is a finite set, which is independent and has rank `k`, but
  the only transversal is `ℕ`, which is dependent.

*Needs:* 3.2; Mathlib `Matroid.comap`, `Matroid.comap_indep_iff`, `Matroid.eRk_comap`,
`Matroid.freeOn`, `Matroid.eRk_freeOn`, `Matroid.restrict`, `Matroid.eRk_mono`. (Proved here,
except as cited.)


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib
import TauCeti.Order.Lattice.Submodular

/-!
# Matroid optimization and submodular functions: target signatures

**This file is not the roadmap.** The roadmap is `README.md`. This file states the roadmap's
headline theorems against the pinned Mathlib and Tau Ceti, each with `sorry`, together with the
definitions they need; every definition has a real body. Every headline theorem of the README is
statable at the pins and is stated here. The README's remaining targets, API lists and Checks are
not restated.

Matroids are Mathlib's `Matroid α`, whose ground set `M.E` is a set in the type `α` and may be
infinite; each statement carries the finiteness it needs. Weights are functions `w : α → R` on the
whole type. Set functions are functions `Finset α → ℝ` or `Finset α → ℕ`, and submodularity is Tau
Ceti's `TauCeti.IsSubmodular` on the lattice `Finset α`. The rank `M.eRk X` of a set is the rank of
`X ∩ M.E`, so sets in rank conditions need not lie in the ground set.
-/

noncomputable section

open Set TauCeti

namespace TauCetiRoadmap.MatroidOptimization

variable {α : Type*} {R : Type*}

/-! ## Layer 1: weighted bases and exchange -/

/-- 1.1 The weight of a set `X` for an element weight `w`: the sum of `w` over `X`. It is used
for finite sets only; on an infinite set whose weights have infinite support the `finsum` is
`0`. -/
def weight [AddCommMonoid R] (w : α → R) (X : Set α) : R :=
  ∑ᶠ e ∈ X, w e

/-- 1.1 A base of maximum weight: a base of `M` whose weight is at least the weight of every base
of `M`. -/
def IsMaxWeightBase [AddCommMonoid R] [LE R] (w : α → R) (M : Matroid α) (B : Set α) : Prop :=
  M.IsBase B ∧ ∀ B', M.IsBase B' → weight w B' ≤ weight w B

/-- 1.2 The symmetric exchange property. For bases `B`, `B'` of a matroid and `e ∈ B \ B'` there
is `f ∈ B' \ B` such that both `B - e + f` and `B' - f + e` are bases. No finiteness is
assumed. -/
theorem exists_symm_exchange {M : Matroid α} {B B' : Set α} (hB : M.IsBase B)
    (hB' : M.IsBase B') {e : α} (he : e ∈ B \ B') :
```

# Suggested.lean (lines 184-195)

```lean
  sorry

/-- 3.5 Rado's theorem on independent transversals. A finite family of finite sets has a system
of distinct representatives that is independent in a matroid `M` if and only if the union of
every `n` of the sets has rank at least `n`. For the free matroid this is Hall's theorem. -/
theorem exists_injective_indep_range_iff {ι : Type*} [Finite ι] (M : Matroid α)
    (t : ι → Finset α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧ M.Indep (range f)) ↔
      ∀ s : Finset ι, (s.card : ℕ∞) ≤ M.eRk (⋃ i ∈ s, (t i : Set α)) := by
  sorry

/-! ## Layer 4: submodular set functions and the Lovász extension -/
```
