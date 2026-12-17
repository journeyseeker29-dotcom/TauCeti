# Blocking review findings on PR #61604 (head 9ca62c51184)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The roadmap products and the interval-reduction lemma are appropriately exposed. The general hyperplane-count lemma is pure linear algebra and is filed under the incidence-algebra file instead of its linear-algebra home.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:84` — `Submodule.natCard_isCoatom_notMem` (q^(m-1) hyperplanes miss a nonzero v) is general linear-algebra infrastructure, so it should not live in `Combinatorics/Enumerative/IncidenceAlgebra`: consumers will not find it there, and importing it pulls in the Möbius machinery. _Fix:_ Move it, still public, to `TauCeti/LinearAlgebra/Dual/` (e.g. `Dual/Submodule.lean` or a new `Dual/Hyperplane.lean`) and import that file here.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

The Möbius results fit `IncidenceAlgebra/Submodule.lean` and the imports are justified, but the generic hyperplane count `Submodule.natCard_isCoatom_notMem` is pure linear algebra placed in an incidence-algebra file.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:82` — `Submodule.natCard_isCoatom_notMem` (number of hyperplanes missing a nonzero vector is `q ^ (m - 1)`) depends on no incidence-algebra or Möbius theory. Placed here, anyone reusing it must also import the incidence-algebra and `Semimodular` modules. _Fix:_ Move it to a linear-algebra file, e.g. a new `TauCeti/LinearAlgebra/Dual/Hyperplane.lean` importing `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.LinearAlgebra.Projection` and `Mathlib.RingTheory.SimpleModule.Basic`, and import that file here.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

Proofs are readable and automation-based, but the fact that a bounded locally finite order is finite is re-derived inline in both `mu_bot_top` and `mu_Icc_submodule`, along with the follow-on Finite → Fintype → LocallyFiniteOrder step. That reasoning should be factored into a lemma.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Submodule.lean:130` — `mu_bot_top` (lines 130-132) and `mu_Icc_submodule` (lines 210-213) each derive `Finite α` from `[LocallyFiniteOrder α]` plus top and bottom elements, in two different ad hoc ways (`Set.Icc_bot_top` in one, a `subset` argument in the other). Both then repeat the `Finite.of_injective` / `Fintype.ofFinite` / `Fintype.toLocallyFiniteOrder` sequence (lines 157-160 and 216-218). _Fix:_ Add a lemma such as `Finite.of_locallyFiniteOrder_of_boundedOrder [Preorder α] [LocallyFiniteOrder α] [BoundedOrder α] : Finite α` (proof: `Set.finite_univ_iff.1 (Set.Icc_bot_top ▸ Set.finite_Icc ⊥ ⊤)`) and use it at both sites. For `Set.Icc W W'`, use the interval's `BoundedOrder` instance instead of the `subset` argument.
