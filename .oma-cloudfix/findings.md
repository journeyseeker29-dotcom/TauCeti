# Blocking review findings on PR #61605 (head ebe86fa85ed)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

Three `private` lemmas in `IncidenceAlgebra/Setoid.lean` are general `Setoid` facts, stated with Mathlib types only, hidden in a Möbius file; they should be relocated and exported. The rest of the surface (the `correspondence` simp lemmas, `iicEquivPi` with its lemmas, `Setoid.finite`, `ker_ite_*`, the `mu_*` theorems) is adequately characterized and annotated.

- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Setoid.lean:152` — `card_quotient_ker_ite` (`Nat.card (Quotient (ker fun x => if x = b then c else x)) = Nat.card α - 1`) is general `Setoid` cardinality infrastructure hidden as `private`. Its companions `ker_ite_rel_self` and `ker_ite_injective` are already public in `Data/Setoid/Finite.lean`. _Fix:_ Move it, public, to `TauCeti/Data/Setoid/Finite.lean` next to `ker_ite_injective`, with a `Setoid.` name such as `Setoid.card_quotient_ker_ite`.
- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Setoid.lean:271` — `card_quotient_comap` (for `σ ≤ π`, the number of classes of `σ.comap Subtype.val` on a class `c` of `π` equals `{C ∈ σ.classes | C ⊆ c}.ncard`) is general block-decomposition infrastructure hidden as `private`. It is the counting companion of `iicEquivPi`. _Fix:_ Move it, public, to `TauCeti/Data/Setoid/Iic.lean`, for example as `Setoid.card_quotient_comap_of_le`.
- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Setoid.lean:98` — `inf_ker_eq_bot_iff` (the `y` with `y ⊓ ker (· = b) = ⊥` are `⊥` and the `ker_ite` relations) is a standalone lattice fact about `Setoid α`, hidden as `private`. Its proof does not use the Möbius function. _Fix:_ Move it, public, to `TauCeti/Data/Setoid/Finite.lean` beside the other `ker_ite` lemmas, as `Setoid.inf_ker_eq_bot_iff`.


### 🟡 naming — request_changes  `claude/claude-opus-5-5`

Names mostly describe their conclusions in standard Mathlib terms, and no notation is introduced; one public lemma name misuses the `_self` suffix.

- `TauCeti/Data/Setoid/Finite.lean:41` — `Setoid.ker_ite_rel_self` proves `(ker fun x => if x = b then c else x) b c`, which relates `b` to a different element `c`. The `_self` suffix means the same argument twice (`sub_self`, and this PR's own `correspondence_self`), so the name reads as reflexivity. _Fix:_ Rename to `ker_ite_rel` (or `rel_ker_ite`) and update the uses in `ker_ite_injective` and `mu_bot_top_add_sum_eq_zero`.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

Several proofs depend on undocumented definitional unfolding of Mathlib's `Setoid.correspondence` and of `⊤`, with no stated relation lemma behind them. `mu_bot_top_int` also contains a seven-lemma `rw ... at hW` chain that breaks on any Mathlib rename.

- `TauCeti/Data/Setoid/Basic.lean:111` — `correspondence_self` uses the hypothesis `h : r.correspondence ⟨r, _⟩ ⟦a⟧ ⟦b⟧` directly as `r a b`. This only works because `Quotient.lift₂` inside the `toFun` of Mathlib's `correspondence` unfolds by definition; the proof has no lemma or comment saying so. `correspondence_top` (line 118) does the same: `trivial` closes `correspondence ⟨⊤,_⟩ ⟦a⟧ ⟦b⟧`. _Fix:_ Add a stated lemma `correspondence_apply_mk : r.correspondence s ⟦x⟧ ⟦y⟧ ↔ (s : Setoid α) x y` (proved by `Iff.rfl`, with a comment that it unfolds `Quotient.lift₂`), and rewrite with it in both proofs.
- `TauCeti/Data/Setoid/Iic.lean:85` — `iicEquivPi_symm_top` closes `(⊤ : ∀ c, Setoid _) c ⟨x,_⟩ ⟨y,_⟩` with `trivial`, which relies on `Pi.top_apply` and the definition of the `Setoid` top unfolding. The same thing happens in `mu_bot_top_add_sum_eq_zero` (IncidenceAlgebra/Setoid.lean:158) with `show (⊤ : Setoid α) c b from trivial`. _Fix:_ Use `by simp` (Mathlib's `Setoid.top_def` is `@[simp]`), or a named lemma such as `Setoid.top_def ▸ trivial`, instead of relying on the definitional unfolding.
- `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra/Setoid.lean:222` — `rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ b), card_univ, ← Nat.card_eq_fintype_card, hn, nsmul_eq_mul] at hW` is a seven-lemma rewrite chain that breaks when any one of these Mathlib names changes. _Fix:_ Keep `rw [sum_congr rfl hterm] at hW`, then normalise the cardinality with one `simp only [sum_const, card_erase_of_mem, mem_univ, card_univ, ← Nat.card_eq_fintype_card, hn, nsmul_eq_mul] at hW` or a `simp … at hW`, and finish with `omega` or `ring` where needed.
