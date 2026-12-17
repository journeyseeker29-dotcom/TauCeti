# Blocking review findings on PR #61605 (head 544863c3c62)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The public surface is mostly minimal with hidden bodies, but two characteristic lemmas lack `@[simp]` and one public theorem name misdescribes its statement.

- `TauCeti/Data/Setoid/Iic.lean:79` — `iicEquivPi_symm_apply_rel` is the characteristic lemma for the inverse of `iicEquivPi`, but it is not `@[simp]`, while the forward `iicEquivPi_apply` is. Users can only simplify `(iicEquivPi π).symm r` through the special cases `_symm_top` and `_symm_comap`. _Fix:_ Tag `iicEquivPi_symm_apply_rel` `@[simp]`, matching `correspondence_symm_apply_rel` in Basic.lean.
- `TauCeti/Data/Setoid/Iic.lean:101` — `coe_quotientEquivClasses_apply` rewrites `↑(π.quotientEquivClasses c)` to its normal form `{x | Quotient.mk π x = c}` for every `c`, but it is not `@[simp]`. As a result, `mu_setoid` has to call it by name. _Fix:_ Add `@[simp]` to `coe_quotientEquivClasses_apply`.
- `TauCeti/Data/Setoid/Finite.lean:91` — The public name `inf_ker_eq_self_eq_bot_iff` contains `eq_self`, which does not occur in the statement. The statement is `y ⊓ ker (· = b) = ⊥ ↔ y = ⊥ ∨ ∃ c ≠ b, y = ker (ite ..)`, so the name points readers to the wrong statement. _Fix:_ Rename it to something like `inf_ker_eq_eq_bot_iff` or `inf_ker_eq_bot_iff_eq_bot_or_ker_ite`, and update its use in IncidenceAlgebra/Setoid.lean.


### 🟡 generality — request_changes  `claude/claude-opus-5-5`

The Möbius statements are at the right level: `mu_bot_top` works over any ring, `iicEquivPi` and the `correspondence` lemmas need no extra hypotheses, and the ℤ-only lemma is private. One declaration is too specific: `Setoid.locallyFiniteOrderOfFinite` is a general fact about finite preorders.

- `TauCeti/Data/Setoid/Finite.lean:52` — `Setoid.locallyFiniteOrderOfFinite [Finite α] : LocallyFiniteOrder (Setoid α)` uses nothing about `Setoid`. Its body `LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _` works for any preorder whose carrier type is `Finite`. So a general fact is stated only for `Setoid`, and the next finite lattice would need its own copy. _Fix:_ State it once for finite preorders, e.g. `noncomputable def LocallyFiniteOrder.ofFinite (β : Type*) [Preorder β] [Finite β] : LocallyFiniteOrder β := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _`, placed in an `Order/Interval/Finset` file. Remove the `Setoid` version and call the general one at its 3 uses in `IncidenceAlgebra/Setoid.lean`; `Finite (Setoid α)` already comes from the `Setoid.finite` instance.


### 🟡 naming — request_changes  `claude/claude-opus-5-5`

One theorem name has a `self` component that its statement does not contain. The other names describe their conclusions, the generic `Setoid` facts are in the `Setoid` namespace, and the PR adds no notation.

- `TauCeti/Data/Setoid/Finite.lean:90` — `inf_ker_eq_self_eq_bot_iff` contains `self`, but nothing in the statement `y ⊓ ker (· = b) = ⊥ ↔ y = ⊥ ∨ ∃ c ≠ b, y = ker …` is compared with itself. The name suggests an `x = x` term or `ker f = f`, which misdescribes the conclusion. _Fix:_ Rename it to `inf_ker_eq_eq_bot_iff` (`ker` of `(· = b)`) or `inf_ker_eq_bot_iff`. Update its use in `mu_bot_top_add_sum_eq_zero` and the module docstrings of `Finite.lean` and the PR text to match.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

`Setoid.inf_ker_eq_self_eq_bot_iff` is a general lattice fact about `Setoid` with no finiteness content, but it sits in `Data/Setoid/Finite.lean`. The rest of the new material is in a fitting home (`Data/Setoid/`, `IncidenceAlgebra/Setoid.lean` next to `IncidenceAlgebra/Pi.lean`), and no import is evidently wrong.

- `TauCeti/Data/Setoid/Finite.lean:91` — `inf_ker_eq_self_eq_bot_iff` describes the relations `y` with `y ⊓ ker (· = b) = ⊥`. It has nothing to do with finiteness, and nothing in `Finite.lean` uses it; its only caller is the Weisner step in `IncidenceAlgebra/Setoid.lean`. Anyone browsing the generic `Setoid` API will not look for it in a file about finiteness. _Fix:_ Move `inf_ker_eq_self_eq_bot_iff` into `TauCeti/Data/Setoid/Basic.lean`. `ker_ite_rel` and `ker_ite_injective` are equally finiteness-free, so move them too, and make `Finite.lean` import `Basic`. Update the module docstrings to match.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

Proofs are generally robust and well factored, but the order-isomorphism `iicEquivPi` proves its order and inverse fields by undocumented definitional unfolding of `≤` and `comap` across the `Set.Iic`/Pi/`Setoid` wrappers.

- `TauCeti/Data/Setoid/Iic.lean:66` — `map_rel_iff'` (`intro h x y hxy; exact h (Quotient.mk π x) (x := ⟨x, rfl⟩) ...` and `intro h c x y hxy; exact h hxy`) relies on `≤` on the `Set.Iic π` subtype, on the Pi type and on `Setoid` all unfolding definitionally to `∀ {x y}, r x y → s x y`, and on `comap` computing definitionally. The proof passes named implicit arguments into the unfolded binder. The same reliance appears, with no comment, in `left_inv`/`right_inv`, which destructure `comap` relations as raw existentials, and in the `invFun` membership proof `fun _ _ ⟨_, hx, hy, _⟩ => ...`. _Fix:_ Rewrite with the explicit lemmas first, e.g. `simp only [← Subtype.coe_le_coe, Pi.le_def, Setoid.le_def, Setoid.comap_rel]` (or `rw [Setoid.le_def]`), then do the intros. Use `Setoid.comap_rel` in `left_inv`/`right_inv` and `Setoid.le_def`/`Set.mem_Iic` for the membership proof. Otherwise add a comment explaining why the defeq is relied on.
