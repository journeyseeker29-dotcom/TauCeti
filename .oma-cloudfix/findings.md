# Blocking review findings on PR #61605 (head 1673363db2e)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The surface is mostly minimal and `iicEquivPi` keeps its body hidden behind characterizing lemmas. However, `inf_ker_eq_bot_iff` has a name that claims a general `ker` statement it does not prove, and the new `Setoid.correspondence` API has no general lemma for the inverse, only its values at `⊥` and `⊤`.

- `TauCeti/Data/Setoid/Finite.lean:82` — The public lemma `Setoid.inf_ker_eq_bot_iff` is stated only for the specific kernel `ker (· = b)`. The name suggests a general characterization of `y ⊓ ker f = ⊥` for an arbitrary `f`, so a later general lemma would clash with it and users who find it by name are misled. _Fix:_ Rename it to something that says which kernel it covers, e.g. `Setoid.inf_ker_eq_self_eq_bot_iff`, and update the docstring list in the module header and the use in `IncidenceAlgebra/Setoid.lean`.
- `TauCeti/Data/Setoid/Basic.lean:111` — The `correspondence` API is incomplete. It gives the forward relation (`correspondence_apply_mk`), but the inverse only gets its values at `⊥` and `⊤` (`correspondence_symm_bot`, `correspondence_symm_top`). There is no lemma for `(r.correspondence.symm t : Setoid α) x y`, so a consumer working with `correspondence.symm` on any other relation must unfold Mathlib's `invFun := comap Quotient.mk' t`. _Fix:_ Add `@[simp] theorem correspondence_symm_apply_rel (r : Setoid α) (t : Setoid (Quotient r)) (x y : α) : (r.correspondence.symm t : Setoid α) x y ↔ t (Quotient.mk r x) (Quotient.mk r y) := Iff.rfl` (or one in `comap` form), and derive `correspondence_symm_bot`/`_top` from it.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

The proofs are mostly robust: the `rfl`/`Iff.rfl` steps are characteristic lemmas of the PR's own definitions, and one of them is commented. `mu_setoid` re-proves by hand a match between classes and quotient points that Mathlib already provides, and the local `LocallyFiniteOrder` construction is pasted three times.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Setoid.lean:222` — `hF` and `hFinj` (about 13 lines of `Quotient.inductionOn` case work) prove by hand that the classes of `π` match `Quotient π` one-to-one, inside the proof of `mu_setoid`. Mathlib's `Setoid.quotientEquivClasses` already provides this bijection. _Fix:_ Reindex the `finprod` along `π.quotientEquivClasses`, using `quotientEquivClasses_mk_eq` to identify each class, instead of the ad hoc `hF`/`hFinj` with `finprod_mem_range`. If the `{x | mk x = c}` form is needed, state it once as a lemma in `TauCeti/Data/Setoid/`.
- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Setoid.lean:154` — The local instance `LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _` for `Setoid` of a finite type is written out three times (lines 154, 220 and 238). _Fix:_ Factor it into one named definition next to the `Setoid.finite` instance in `TauCeti/Data/Setoid/Finite.lean` (for example, `Setoid.locallyFiniteOrderOfFinite`), and use it in all three places.
