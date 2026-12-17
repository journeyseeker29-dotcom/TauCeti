# Blocking review findings on PR #61828 (head 87ea5307761)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The public surface is minimal and matches the roadmap (the ball bound and Quenell's bound). One general graph-spectral lemma is hidden as `private` instead of being made public in its canonical home.

- `TauCeti/Combinatorics/SimpleGraph/AdjMatrix/Quenell.lean:164` — `le_largestEigenvalue_induce_of_smul_le_mulVec` is general infrastructure but is `private`. It says: if `f ≥ 0` vanishes outside `s`, is positive somewhere on `s` and satisfies `μ f ≤ A f` on `s`, then `μ ≤ (G.induce s).largestEigenvalue`. Nothing in its statement or proof involves balls, distance or `treeSeq`. _Fix:_ Move it, public, to `TauCeti/Combinatorics/SimpleGraph/AdjMatrix/Eigenvalues.lean`, next to `largestEigenvalue` and `dotProduct_mulVec_adjMatrix_le`, or to `SeparatedSets.lean`. Consider also adding the version without `induce` (`s = univ`) for `G.largestEigenvalue`.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

The proofs are generally robust, but one step in `lt_largestEigenvalue_induce_ball` closes a goal by undocumented definitional unfolding of `⊥.Adj`. The trigonometric recurrence step in `mul_treeSeq_eq` is also written out twice.

- `TauCeti/Combinatorics/SimpleGraph/AdjMatrix/Quenell.lean:306` — In the `k = 1` branch, `rw [h] at hadj; exact hadj` closes the goal `False` with `hadj : (⊥ : SimpleGraph _).Adj _ _`. This works only because `⊥.Adj` unfolds definitionally to `False`, and nothing documents it. _Fix:_ Use the explicit lemma: `exact (bot_adj _ _).mp (h ▸ hadj)`, or `rw [h, bot_adj] at hadj; exact hadj`, or `simp [h] at hadj`.
- `TauCeti/Combinatorics/SimpleGraph/AdjMatrix/Quenell.lean:131` — In `mul_treeSeq_eq`, `hc` and `hs'` repeat the same recurrence argument, including identical copies of `e1`/`e2`. The step also contains `rw [show j + 1 + 1 = j + 2 from rfl, ...]`, which rewrites with a definitional equality. _Fix:_ Prove the angle identities `e1`/`e2` once and use them in both `hc` and `hs'`, or factor out a small private lemma `cos/sin ((j+2) θ) = 2 cos θ · _((j+1) θ) - _(j θ)`. Then drop the `show … from rfl` rewrite, or replace it with a `Nat.cast`/`push_cast` normalisation.
