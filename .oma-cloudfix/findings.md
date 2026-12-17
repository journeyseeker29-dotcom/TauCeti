# Roadmap README, MobiusFunctionsOfLattices section 4.1

### 4.1 The Möbius function of the partition lattice

Let `α` be finite and `σ ≤ π` partitions of `α`. Then `μ(σ, π)` is the product, over the blocks
`B` of `π`, of `(−1)^(k_B − 1) (k_B − 1)!`, where `k_B ≥ 1` is the number of blocks of `σ`
contained in `B`. In particular, for `α` with `n ≥ 1` elements, `μ(⊥, ⊤) = (−1)^(n−1) (n − 1)!`.

*Route.* ([EC1, Example 3.10.4]; the product decomposition, which [EC1] leaves to the reader, is
written out here.) The partitions of a finite type are finitely many relations on it, so they
form a finite lattice.
*Step 1: `μ(⊥, ⊤)`.* Let `β` have `n ≥ 1` elements; we show `μ(⊥, ⊤) = (−1)^(n−1) (n − 1)!` by
induction on `n`. For `n = 1`, `⊥ = ⊤` and `μ = 1`. For `n ≥ 2` fix `b ∈ β` and let `e` be the
partition with the two blocks `β \ {b}` and `{b}`, so `e ≠ ⊤`. Tau Ceti's Weisner theorem in the
order dual of the partition lattice, with `mu_toDual`, gives `∑ μ(y, ⊤) = 0` over the partitions
`y` with `y ⊓ e = ⊥`. The meet relates two elements when both partitions do, so `y ⊓ e = ⊥` says
that `y` relates no two distinct elements of `β \ {b}`: `y = ⊥`, or `y = y_c` with the single
block `{b, c}` of size two, for one of the `n − 1` elements `c ≠ b`. Mathlib's
`Setoid.correspondence` is an order isomorphism from the partitions above `y_c` to the
partitions of the quotient by `y_c`, which has `n − 1` elements, sending `y_c` to `⊥` and `⊤` to
`⊤`; by 1.1 and induction `μ(y_c, ⊤) = (−1)^(n−2) (n − 2)!`. Hence
`μ(⊥, ⊤) = −(n − 1) (−1)^(n−2) (n − 2)! = (−1)^(n−1) (n − 1)!`.
*Step 2: intervals.* Let `γ` be the set of blocks of `σ` (the quotient by `σ`) and `ρ` the
partition of `γ` that `Setoid.correspondence` assigns to `π`; it identifies `[σ, π]` with
`[⊥, ρ]`. Next, `[⊥, ρ]` is order-isomorphic to the product, over the blocks `c` of `ρ`, of the
partition lattices of `c`: send `r ≤ ρ` to its restrictions to the blocks, and a family of
partitions of the blocks to the relation that relates two elements when they lie in one block
and that block's partition relates them. These maps are inverse and monotone, because `r ≤ ρ`
relates only elements of one block. By 1.1 and 1.2,
`μ(σ, π) = ∏_c μ(⊥, ⊤)` over the partition lattices of the blocks `c`, and Step 1 evaluates each
factor. The blocks `c` of `ρ` correspond to the blocks `B` of `π`, `c` consisting of the blocks
of `σ` contained in `B`, so `#c = k_B ≥ 1`.

*Needs:* 1.1, 1.2; Tau Ceti `IncidenceAlgebra.sum_filter_sup_eq_top_mu_bot_eq_zero`; Mathlib
`IncidenceAlgebra.mu_toDual`, `Setoid.completeLattice`, `Setoid.correspondence`,
`Setoid.classes`, `Fintype.toLocallyFiniteOrder`.

**Checks.**

- `μ(⊥, ⊤) = 2, −6, 24` for `n = 3, 4, 5`, on lattices with `5, 15, 52` elements.
- On `{1, …, 5}`, `σ = 1|2|3|45` and `π = 123|45`: the block `123` contains three blocks of
  `σ` and `45` one, so `μ(σ, π) = 2 · 1 = 2`.
- `σ = π`: every block of `π` contains one block of `σ`, and `μ = 1`.
- Empty `α`: `⊥ = ⊤`, there are no blocks, the empty product is `1 = μ(⊥, ⊤)`. The formula
  `(−1)^(n−1) (n − 1)!` itself is stated only for `n ≥ 1`.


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

# Suggested.lean (lines 77-88)

```lean
  sorry

/-- 4.1 The Möbius function of the lattice of set partitions (equivalence relations, finer below
coarser): for `σ ≤ π`, `μ(σ, π)` is the product over the blocks `B` of `π` of
`(-1)^(k - 1) (k - 1)!`, where `k` is the number of blocks of `σ` contained in `B`. -/
theorem mu_setoid {α : Type*} [Finite α] [LocallyFiniteOrder (Setoid α)]
    [DecidableEq (Setoid α)] {σ π : Setoid α} (h : σ ≤ π) :
    mu ℤ σ π = ∏ᶠ B ∈ π.classes,
      (-1) ^ ({C ∈ σ.classes | C ⊆ B}.ncard - 1) *
        (({C ∈ σ.classes | C ⊆ B}.ncard - 1).factorial : ℤ) := by
  sorry

```
