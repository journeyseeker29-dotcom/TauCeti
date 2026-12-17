# Blocking review findings on PR #61604 (head 75f9d02f660)

### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

`Submodule.natCard_isCoatom_notMem` and its whole file re-derive a special case of Tau Ceti's existing `Submodule.natCard_isCompl` (at `p = K ∙ v`), using the same coset/projection argument. The other new declarations are genuinely new and reuse existing API.

- `TauCeti/LinearAlgebra/Dual/Hyperplane.lean:37` — `Submodule.natCard_isCoatom_notMem` (q^(m-1) hyperplanes missing v) is the `p = K ∙ v` case of the existing `Submodule.natCard_isCompl`, because the hyperplanes missing `v` are exactly the complements of `K ∙ v`. The proof repeats natCard_isCompl's argument (coset of a kernel, projection, natCard_eq_pow_finrank). _Fix:_ Delete Hyperplane.lean. In `mu_bot_top`, prove `hcard` via `Nat.card_congr (Equiv.subtypeEquivRight …)` onto `{q // IsCompl (K ∙ v) q}`, then `rw [natCard_isCompl, finrank_span_singleton hv, one_mul]`. For the iff, use `isCompl_span_singleton_of_isCoatom_of_notMem` one way, and `IsCompl.isAtom_iff_isCoatom` plus disjointness the other way. Import TauCeti.LinearAlgebra.Submodule.CardFinrank instead.
