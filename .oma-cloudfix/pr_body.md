This PR proves the edge distribution of the Paley graph, target 3.3 `abs_card_interedges_paleyGraph_sub_le` of the `PaleyGraphsAndCharacterSums` README (section 3.3, "Edge distribution"). For a finite field with `q ≡ 1 (mod 4)` elements and any sets `S`, `T` of vertices, the number `e(S, T)` of ordered adjacent pairs in `S × T` satisfies `|e(S, T) - |S||T|/2| ≤ (√q + 2) √(|S||T|) / 2`. The statement is the `Suggested.lean` signature unchanged, with the existing `TauCeti.paleyGraph` and its decidability instance on `main`.

Proof sketch (the README's route). By `TauCeti.adjEigenvalues_paleyGraph`, every adjacency eigenvalue after the first has absolute value at most `β = (√q + 1)/2`, and the last one equals `-β`. So the nontrivial spectral radius is exactly `β` (`TauCeti.nontrivialSpectralRadius_paleyGraph`). The graph is `(q - 1)/2`-regular (`paleyGraph_isSRGWith`), so the expander mixing lemma `SimpleGraph.abs_card_interedges_sub_le` gives the sharper bound `|e(S, T) - (q - 1) s t / (2q)| ≤ β √(s t (1 - s/q)(1 - t/q))` (`TauCeti.abs_card_interedges_paleyGraph_sub_le'`). Then `√(s t (1 - s/q)(1 - t/q)) ≤ √(s t)`, and moving the centre to `s t / 2` costs `s t / (2q) ≤ √(s t) / 2` because `√(s t) ≤ q`.

New file `TauCeti/Combinatorics/SimpleGraph/Paley/EdgeDistribution.lean` (144 lines):
- `TauCeti.nontrivialSpectralRadius_paleyGraph`: for `q ≡ 1 (mod 4)`, `(paleyGraph F).nontrivialSpectralRadius = (√q + 1)/2`.
- `TauCeti.abs_card_interedges_paleyGraph_sub_le'`: the expander mixing lemma for the Paley graph, centred at `(q - 1) s t / (2q)`.
- `TauCeti.abs_card_interedges_paleyGraph_sub_le`: the roadmap target.

Milestone: this closes target 3.3 (edge distribution) of layer 3 of the roadmap. Targets 3.1 and 3.2 are already on `main` (`Paley/Clique.lean`), so with this PR every layer-3 target is on `main`. The remaining roadmap work lies outside layer 3.

References (also cited in the file): Y. Zhao, *Graph Theory and Additive Combinatorics*, Theorem 3.3.12 and Example 3.1.10; Brouwer–Haemers, *Spectra of Graphs*, Propositions 4.3.2 and 9.1.1. No Mathlib material is vendored.

Roadmap: PaleyGraphsAndCharacterSums

<!--tauceti-target:v1 {"focus":"PaleyGraphsAndCharacterSums","id":"paley-edge-distribution"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no Paley graph (`grep -ril paley` in `Mathlib/Combinatorics` finds nothing). Its only `interedges` bounds are the regularity-lemma ones, with no spectral discrepancy bound, so none of the three declarations has a Mathlib counterpart.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. I grepped `TauCeti/` for `nontrivialSpectralRadius`, `abs_card_interedges_sub_le`, `interedges` and `paleyGraph`. The only hits are the general expander mixing lemma `SimpleGraph.abs_card_interedges_sub_le` and the API `nontrivialSpectralRadius_le_iff` / `abs_adjEigenvalues_le_nontrivialSpectralRadius`, which this PR reuses. No Paley-specific spectral-radius or discrepancy statement exists. The lead screened the open PRs (2026-12-17) and found none covering this target.
- Q3 Hypotheses: checked — all three theorems take `[Field F] [Finite F] [DecidableEq F]` and `hF : Nat.card F % 4 = 1`; `S T` carry no hypotheses (the empty case holds with both sides `0`). `[Field F]` is needed to state `paleyGraph F`. `[Finite F]` and `[DecidableEq F]` are needed to state: the `interedges` count uses the existing instance `instDecidableRelPaleyGraphAdj`, which requires both, and `nontrivialSpectralRadius` also needs `Fintype F`, from `Fintype.ofFinite`. `hF` is kept in each theorem. Counterexamples: for `nontrivialSpectralRadius_paleyGraph`, over `𝔽₃` the graph is `K₃` with spectrum `2, -1, -1`, so the radius is `1 ≠ (√3 + 1)/2`. For `abs_card_interedges_paleyGraph_sub_le'`, over `𝔽₇` with `S = T = 𝔽₇` (graph `K₇`) the left side is `|42 - 21| = 21` and the right side is `0`. For `abs_card_interedges_paleyGraph_sub_le`, the same `𝔽₇` case gives `|42 - 49/2| = 17.5 > (√7 + 2)·7/2 ≈ 16.26`.
- Q4 Section variables: checked — the only `variable` line is `{F} [Field F] [Finite F] [DecidableEq F]`, and all three are used by every theorem's statement (see Q3). There is no `omit`, and none is needed.
- Q5 Proofs of at most 50 lines: checked — the longest proof is `abs_card_interedges_paleyGraph_sub_le`, at 40 lines. The other two are 12 and 7 lines.

Verification: on a Linux runner I ran `lake build TauCeti.Combinatorics.SimpleGraph.Paley.EdgeDistribution` and it succeeded (no errors, no warnings). `#print axioms` on the three theorems gives `[propext, Classical.choice, Quot.sound]`. `lake test` and `lake lint` were not run; they are left to CI.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

