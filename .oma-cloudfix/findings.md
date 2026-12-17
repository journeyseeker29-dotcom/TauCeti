# Blocking review findings on PR #61820 (head 444c35ee730)

### 🟡 generality — request_changes  `claude/claude-opus-5-5`

The main Lloyd statements match or weaken the roadmap's Suggested hypotheses, and the kernel identities are at the natural ℤ-valued level. One new public lemma, `exists_hammingDist_eq`, assumes a finite alphabet that its claim does not need.

- `TauCeti/InformationTheory/Hamming/Ball.lean:130` — `exists_hammingDist_eq` takes `[Finite α]` only because its proof counts words with `card_filter_hammingDist_eq`. The claim holds for any alphabet with two letters: change `m` coordinates of `x` to a different letter. _Fix:_ Use the signature `theorem exists_hammingDist_eq [Nontrivial α] (x : ι → α) {m : ℕ} (hm : m ≤ Fintype.card ι) : ∃ y, hammingDist x y = m`, with no `[Finite α]`. Prove it constructively: pick `s` with `#s = m` (`Finset.exists_subset_card_eq`) and set `y i = if i ∈ s then (some letter ≠ x i) else x i` (`exists_ne`). The existence statement then holds for infinite alphabets too.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

The Krawtchouk kernel identities and `exists_hammingDist_eq` are well placed, and no import is evidently wrong. The general link between perfect codes and perfect sets of the Hamming scheme is in the Lloyd file, where users have to import the polynomial and kernel machinery to get it.

- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:76` — `isPerfectSet_hammingRel_iff` and `card_filter_hammingDist_le_eq_one_of_isPerfectSet` (line 83) are general facts about `hammingRel` and `IsPerfectSet`. They use no Krawtchouk theory and nothing about Lloyd. In `Lloyd.lean`, anyone who wants the link between perfect codes and perfect sets must import Krawtchouk kernels and polynomial roots. _Fix:_ Move both theorems to `TauCeti/Combinatorics/AssociationScheme/Hamming.lean`, next to `hammingRel_val`, and add `import TauCeti.Combinatorics.AssociationScheme.PerfectSet` there. That module only imports `AssociationScheme.Basic` and `DoubleCounting`. Then drop the now-unneeded public import of `PerfectSet` from `Lloyd.lean`, unless its statements still need it.
