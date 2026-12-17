# Blocking review findings on PR #61589 (head e72a9ec12b7)

### 🟡 generality — request_changes  `claude/claude-opus-5-5`

`Finset.foldSupOrderIso` and its two `@[simp]` lemmas require `A` to be exactly the atom set via an iff, but only the forward direction is used, so the public API is less general than its proof. The main theorem matches the roadmap signature.

- `TauCeti/Order/Lattice/Distributive.lean:83` — `foldSupOrderIso` takes `hA : ∀ a, a ∈ A ↔ s ⋖ a ∧ a ≤ t` but uses only `(hA a).1`, so it needlessly requires `A` to be the full atom set. The natural statement is that `[s, t]` is boolean over any finite set of atoms whose join with `s` is `t`. The same over-strong hypothesis is on `coe_foldSupOrderIso_apply` and `coe_foldSupOrderIso_symm_apply`. _Fix:_ Weaken to `hA : ∀ a ∈ A, s ⋖ a ∧ a ≤ t` in `foldSupOrderIso` and both simp lemmas, and replace `(hA x).1 hx` with `hA x hx`. In `mu_eq_neg_one_pow_of_forall`, pass `fun a ha => (hA a).1 ha` and keep the iff locally to derive `h`.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

The Möbius theorem sits correctly in `IncidenceAlgebra/Distributive.lean`, `foldSupOrderIso` fits `Order/Lattice/Distributive.lean`, and no import is unused or overly broad. However, the general `Finset.fold` bound lemmas for any join-semilattice are placed in the distributive-lattice file instead of a Finset fold file.

- `TauCeti/Order/Lattice/Distributive.lean:43` — The `SemilatticeSup` section (`Finset.fold_sup_le_iff`, `Finset.le_fold_sup_init`, `Finset.le_fold_sup_of_mem`) only needs `[SemilatticeSup L]` and refines Mathlib's `Finset.fold_op_rel_iff_and`. These lemmas have no distributivity or interval content, so a file about distributive-lattice intervals is the wrong home for them. _Fix:_ Move the three lemmas to a new `TauCeti/Data/Finset/Fold.lean` (importing `Mathlib.Data.Finset.Fold`), matching `Mathlib/Data/Finset/Fold.lean`. Then import that file from `Order/Lattice/Distributive.lean`.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

The PR builds its own API for the join `s ⊔ ⨆ b ∈ B, b` as `B.fold (· ⊔ ·) s id`. Mathlib's `Finset.sup'` already covers this join for any `SemilatticeSup`, with or without a bottom element, as `(insert s B).sup' (insert_nonempty s B) id`; its lemmas `sup'_le_iff`, `le_sup'`, `sup'_mono` and `sup'_inf_distrib_left` provide the bounds, monotonicity and distributivity that this PR proves again.

- `TauCeti/Order/Lattice/Distributive.lean:48` — `fold_sup_le_iff`, `le_fold_sup_init` and `le_fold_sup_of_mem` repeat Mathlib's bounds for the nonempty supremum `sup'`. The PR adds a fold-based API alongside it only because it writes the join as a `fold`. _Fix:_ Write the join as `(insert s B).sup' (insert_nonempty s B) id` and delete the three lemmas. Use `by simp [sup'_le_iff]` (with `forall_mem_insert`) for the iff, `le_sup' id (mem_insert_self s B)` for the init bound, and `le_sup' id (mem_insert_of_mem hb)` for membership.
- `TauCeti/Order/Lattice/Distributive.lean:61` — The proof of `inf_fold_sup_of_covBy` re-derives by induction that `⊓` distributes over a finite join (`inf_sup_left` at each `fold_insert` step). Mathlib already proves this. _Fix:_ With the `sup'` form, rewrite with `Finset.sup'_inf_distrib_left` to get `(insert s B).sup' _ (x ⊓ ·)`. Then replace each term using `CovBy.eq_or_eq` plus `sup'_congr`, or prove it by antisymmetry with `sup'_le_iff`/`le_sup'`; no hand-written induction is needed.
- `TauCeti/Order/Lattice/Distributive.lean:114` — The monotonicity argument for the forward map of `foldSupOrderIso` (`fold_sup_le_iff.2 ⟨le_fold_sup_init, fun _ hb => le_fold_sup_of_mem (hBB' hb)⟩`) re-derives `Finset.sup'_mono`. _Fix:_ Once the map is written with `sup'`, use `Finset.sup'_mono id (insert_subset_insert s hBB') _`.
