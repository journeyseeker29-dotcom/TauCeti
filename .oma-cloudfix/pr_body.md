This PR proves the Möbius function of a distributive lattice. This is the target `IncidenceAlgebra.mu_distribLattice` of the `MobiusFunctionsOfLattices` README, §5.2 "Distributive lattices". The statement: in a locally finite distributive lattice with `s ≤ t`, `μ(s, t) = (-1) ^ k` if `t` is the join of the `k` atoms of `[s, t]` (every `u ∈ [s, t]` above all of them is `t`), and `μ(s, t) = 0` otherwise.

The PR adds two files:
- New leaf `TauCeti/Order/Lattice/Distributive.lean`, with the order theory: the fold bounds `Finset.fold_sup_le_iff`, `Finset.le_fold_sup_init` and `Finset.le_fold_sup_of_mem` (for any join-semilattice), `Finset.inf_fold_sup_of_covBy` (the distributive identity below) and `Finset.foldSupOrderIso`, the order isomorphism between the subsets of the atoms and `[s, t]`, with `@[simp]` lemmas `coe_foldSupOrderIso_apply` and `coe_foldSupOrderIso_symm_apply`.
- New leaf `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Distributive.lean`. It has the theorem, with the `Suggested.lean` signature unchanged, and one private helper, `mu_eq_neg_one_pow_of_forall`, whose proof only rewrites along the isomorphism.

With this PR, milestone 5.2 is complete; nothing of the target remains.

Proof sketch.
- If `t` is not the join of the atoms, the theorem is 5.1, `mu_eq_zero_of_forall_covBy_le`.
- Otherwise let `A` be the set of atoms of `[s, t]` and `φ B = s ⊔ ⨆ b ∈ B, b`, written as a `Finset.fold` because `L` need not have a bottom element. For `s ≤ x`, distributivity gives `x ⊓ φ B = φ {b ∈ B | b ≤ x}` (`Finset.inf_fold_sup_of_covBy`), since `x ⊓ b` is `b` or `s` for an atom `b` (`CovBy.eq_or_eq`).
- With the fold bounds `Finset.fold_sup_le_iff`, `Finset.le_fold_sup_init` and `Finset.le_fold_sup_of_mem` (from `Finset.fold_op_rel_iff_and`), this makes `B ↦ φ B` and `x ↦ {a ∈ A | a ≤ x}` inverse monotone maps between the subsets of `A` and `[s, t]` (`Finset.foldSupOrderIso`).
- `OrderIso.mu_eq_mu_of_Icc` (1.1) moves `μ` to the subsets of `A`, where `Finset.mu_eq_neg_one_pow_card_sdiff` gives `(-1) ^ #A`.

References: R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.9.6, cited in the module docstring. The `PaperLib` library of `google-deepmind/formal-papers` proves `IncidenceAlgebra.mu_distribLattice_apply` (`PaperLib/Order/MobiusInversion/CrapoComplement.lean`) with a different condition, that `[s, t]` is relatively complemented. The module docstring credits it; this PR does not copy or use it. No Mathlib material is vendored.

Roadmap: MobiusFunctionsOfLattices

<!--tauceti-target:v1 {"focus":"MobiusFunctionsOfLattices","id":"distributive-lattice-mu"}-->

Quality pass:
- Q1 Mathlib duplicates: checked, no change. I grepped `Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean` and `Mathlib/Order` for Möbius values on distributive or boolean lattices and for an isomorphism of an interval with the subsets of its atoms; none exists. The fold bound is Mathlib's `Finset.fold_op_rel_iff_and`. The finite-set case comes from Tau Ceti's `Finset.mu_eq_neg_one_pow_card_sdiff`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked, no change. On fresh `main` I grepped `TauCeti/` for `mu_distribLattice`, distributive lattices in `IncidenceAlgebra`, `foldSupOrderIso`, `inf_fold_sup`, `fold_sup_le` and `le_fold_sup`, and Mathlib for the same names; none exists. I also searched the open and merged PRs on GitHub and all open PRs on git.taucetiproject.org (pages 1-17) for `distributive-lattice-mu`, `mu_distribLattice` and "distributive" on 2026-12-17; none covers this target. I reused `mu_eq_zero_of_forall_covBy_le`, `OrderIso.mu_eq_mu_of_Icc` and `Finset.mu_eq_neg_one_pow_card_sdiff`.
- Q3 Hypotheses: checked every added declaration and hypothesis. Each one has a counterexample once it is dropped. `M₃` is the diamond lattice with atoms `a, b, c`.
  - `Finset.fold_sup_le_iff`, `Finset.le_fold_sup_init`: no hypotheses beyond `[SemilatticeSup L]`, which is needed to state `⊔`.
  - `Finset.le_fold_sup_of_mem`: drop `hb`, then `ℕ` with `B = ∅`, `s = 0` and `b = 1`: the fold is `0` and `1 ≤ 0` fails.
  - `Finset.inf_fold_sup_of_covBy`: drop distributivity, then `M₃` with `s = 0̂`, `B = {a, b}` and `x = c`: the left side is `c`, the right side `0̂`. Drop `hsx`, then the chain `0 < 1` with `s = 1`, `x = 0` and `B = ∅`: the left side is `0`, the right side `1`. Drop `hB`, then the chain `0 < 1 < 2` with `s = 0`, `B = {2}` and `x = 1`: the left side is `1`, the right side `0`.
    `[DecidableLE L]` is needed to state the filter.
  - `Finset.foldSupOrderIso`: drop `hA`, then the chain `0 < 1 < 2` with `s = 0`, `t = 2` and `A = {2}`: `h` holds, but the 2 subsets of `A` and the 3 elements of `[0, 2]` admit no bijection. Drop `hst`, then `ℕ` with `s = 1`, `t = 0` and `A = ∅`: `[1, 0]` is empty, while the subsets of `∅` are one. Drop `h`, then the chain `0 < 1 < 2` with `s = 0`, `t = 2`, `A = {1}`: 2 subsets against 3 elements. Drop distributivity, then `M₃` with `A = {a, b, c}`: 8 subsets against 5 elements. The two `@[simp]` lemmas carry the same hypotheses only to name the isomorphism.
  - `mu_eq_neg_one_pow_of_forall`: drop `hst`, then `ℕ` with `s = 1`, `t = 0`: `μ = 0`, but the right side is `(-1) ^ 0 = 1` (the condition holds vacuously). Drop `h`, then the chain `0 < 1 < 2`: `μ(0, 2) = 0` but the right side is `-1`. Drop distributivity, then `M₃`: `μ(0̂, 1̂) = 2 ≠ (-1) ^ 3`.
  - `mu_distribLattice`: drop `hst`, then `ℕ` with `s = 1`, `t = 0`, as above. Drop distributivity, then `M₃`, as above.
  - `[LocallyFiniteOrder L] [DecidableEq L]` are needed to state `mu`.
- Q4 Section variables: checked. `IncidenceAlgebra/Distributive.lean` has no `variable` declarations. In `Order/Lattice/Distributive.lean`, `{L : Type*}` is used by every declaration; the `SemilatticeSup` section declares `[SemilatticeSup L] {s x b : L} {B : Finset L}`, each included only where a lemma uses it (`x` in `fold_sup_le_iff`, `b` in `le_fold_sup_of_mem`); and `[DistribLattice L] [DecidableLE L] {s t : L} {A : Finset L}` are declared after `inf_fold_sup_of_covBy` and used by `foldSupOrderIso` and both `@[simp]` lemmas.
- Q5 Proofs of at most 50 lines: checked. The longest body is `Finset.foldSupOrderIso`, at 34 lines; `mu_eq_neg_one_pow_of_forall` is now 6 lines of rewriting.

Verification: on current `main`, I ran `lake build TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Distributive` (success, no warnings; it builds the new Order leaf too). I checked `#print axioms` for `IncidenceAlgebra.mu_distribLattice`, `Finset.foldSupOrderIso`, `Finset.inf_fold_sup_of_covBy`, `Finset.fold_sup_le_iff`, `Finset.le_fold_sup_of_mem` and `Finset.coe_foldSupOrderIso_symm_apply` in a scratch file with `lake env lean`: only `propext`, `Classical.choice`, `Quot.sound`. `lake test` and `lake lint` cannot run on my Windows machine and are left to CI.

🤖 Generated with [Claude Code](https://claude.com/claude-code)



