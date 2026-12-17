# Roadmap README, MobiusFunctionsOfLattices section 3.1

### 3.1 The Möbius function of the subspace lattice

Let `K` be a finite field with `q` elements, `V` a `K`-vector space and `W ≤ W'` subspaces such
that `W'/W` has finite dimension `m`. Then in the interval `[W, W']`, ordered by inclusion,
`μ(W, W') = (−1)^m q^(m choose 2)`.

*Route.* ([EC1, Example 3.10.2], with the count of coatoms proved here.) *Step 1: reduction to
`μ(0, U)`.* Mathlib's `Submodule.mapIic W'` identifies the subspaces of `W'` with `Set.Iic W'`; it
sends the subspaces containing `W.submoduleOf W'` onto `[W, W']`, and
`Submodule.comapMkQRelIso` identifies those with the subspaces of `U = W'/W`. The composite is an
order isomorphism from `Submodule K U` onto `[W, W']` sending `0` to `W` and `U` to `W'`, so by 1.1
it suffices to show `μ(0, U) = (−1)^m q^(m choose 2)` in `Submodule K U` for every `K`-vector space
`U` of finite dimension `m`. Such a `U` is finite (`Module.finite_of_finite`), hence so is
`Submodule K U` (a subspace is determined by its set of elements), and it has a
`LocallyFiniteOrder` instance (`Fintype.toLocallyFiniteOrder`).
*Step 2: induction on `m`.* For `m = 0`, `0 = U` and `μ = 1`. For `m ≥ 1` pick `v ≠ 0` in `U` and
put `a = K v`, of dimension `1`, so `0 ⋖ a`. A subspace `t` is a coatom of `Submodule K U` exactly
when `dim t = m − 1`: dimension is strictly monotone (`Submodule.finrank_lt_finrank_of_lt`), and if
`t ⋖ U` and `w ∉ t` then `t ⊔ K w = U`, of dimension at most `dim t + 1`
(`Submodule.finrank_sup_add_finrank_inf_eq`). Moreover `a ≰ t` exactly when `v ∉ t`. Subspaces form
a modular, hence upper semimodular, lattice, so 2.2 gives `μ(0, U) = −∑ μ(0, t)` over the
hyperplanes `t` with `v ∉ t`. For each, `Submodule.mapIic t` identifies `[0, t]` with
`Submodule K t`, so by 1.1 and induction (`dim t = m − 1`)
`μ(0, t) = (−1)^(m−1) q^((m−1) choose 2)`. *Count.* There are `q^(m−1)` such hyperplanes. They correspond bijectively to the
linear forms `f` on `U` with `f(v) = 1`, by `f ↦ ker f`: `ker f` is a hyperplane missing `v`; `f`
is determined by its kernel and `f(v) = 1`, since `U = ker f ⊕ K v`; and for a hyperplane `H`
missing `v`, `U = H ⊕ K v` and the coefficient of `v` is such an `f`. The map `f ↦ f(v)` from the
dual space, of dimension `m` (`Subspace.dual_finrank_eq`), to `K` is linear and onto, because some
form does not vanish at `v ≠ 0` (`Module.forall_dual_apply_eq_zero_iff`); its fibres are the cosets
of its kernel, so the fibre over `1` has `q^m / q = q^(m−1)` elements (`Module.card_eq_pow_finrank`).
Finally `q^(m−1) · q^((m−1) choose 2) = q^(m choose 2)`.

*Needs:* 1.1, 2.2; Mathlib `Submodule.mapIic`, `Submodule.comapMkQRelIso`, `Submodule.submoduleOf`,
`Module.finite_of_finite`, `Fintype.toLocallyFiniteOrder`, `Submodule.instIsModularLattice`,
`IsModularLattice.to_isUpperModularLattice`, `Submodule.finrank_sup_add_finrank_inf_eq`,
`Submodule.finrank_lt_finrank_of_lt`, `Subspace.dual_finrank_eq`,
`Module.forall_dual_apply_eq_zero_iff`, `Module.card_eq_pow_finrank`.

**Checks.**

- `m = 0` (`W = W'`): `1`; `m = 1`: `−1`, for every `q`.
- `K = F₂`, `W = 0`, `W' = K²`: five subspaces (`0`, three lines, `K²`),
  `μ(0, K²) = −(1 − 3) = 2 = 2^1`.
- `K = F₂`, `W = 0`, `W' = K³`: sixteen subspaces and `μ(0, K³) = −8 = (−1)^3 2^3`; the exponent
  `m (m − 1)` in place of `m choose 2` would give `−64`.
- `K = F₄` (`q = 4`, not prime), `W = 0`, `W' = K²`: five lines and `μ(0, K²) = −(1 − 5) = 4`.
- `V` need not be finite-dimensional: in the space of finitely supported sequences over `K`, with
  `W` the sequences vanishing at index `0` and `W' = V`, `W'/W` has dimension `1`, the interval
  `[W, V]` has two elements and `μ(W, V) = −1`.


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

# Suggested.lean (lines 66-78)

```lean
end Semimodular

/-- 3.1 An interval `[W, W']` of subspaces of a vector space over a finite field with `q`
elements, with `W' / W` of finite dimension `m`, is a poset in its own right, and its Möbius
function from its least to its greatest element is `(-1)^m q^(m choose 2)`. -/
theorem mu_Icc_submodule {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    {W W' : Submodule K V} (h : W ≤ W') [FiniteDimensional K (W' ⧸ W.submoduleOf W')]
    [LocallyFiniteOrder (Set.Icc W W')] [DecidableEq (Set.Icc W W')] :
    mu ℤ (⟨W, le_rfl, h⟩ : Set.Icc W W') ⟨W', h, le_rfl⟩ =
      (-1) ^ Module.finrank K (W' ⧸ W.submoduleOf W') *
        (Nat.card K : ℤ) ^ (Module.finrank K (W' ⧸ W.submoduleOf W')).choose 2 := by
  sorry

```
