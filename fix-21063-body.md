Roadmap: DecoratedRadoGroups

This PR proves that, on a countable vertex set, a decorated graph is weakly Rado if and only if it is Rado up to scaling (`TauCeti.DecoratedGraph.isRadoUpToScaling_iff_isWeaklyRado`). `main` has the implication from Rado up to scaling to weakly Rado; the converse is new.

The target is §1.5 "Weakly Rado is Rado up to scaling" of `DecoratedRadoGroups/README.md` (`isRadoUpToScaling_iff_isWeaklyRado` in `Suggested.lean`; Koymans–Pagano, Propositions 2.5 and 3.7). It is the last open target of Layer 1, "decorated graphs". Two statements of §2.4 are needed on the way and are included: each request has infinitely many realizers, and each level `n ≥ 1` is taken infinitely often. What remains of Layer 2 after this PR is the relational encoding (§2.1), the extension-pair characterization (§2.2), uniqueness and homogeneity (§2.3), and the comparison of the labels out of the two infinite vertices (§2.4); Layers 3–5 are open.

The new file is `TauCeti/Combinatorics/DecoratedGraph/WeaklyRado.lean`.

- `Request.restrict` (in `Rado.lean`, next to `Request`) forgets the labels at the vertices outside a smaller set, commutes with `Request.scaleInc` and `Request.ofLabelTwoEq`, and `Request.exists_restrict_eq` says that every request is such a restriction. So a weakly Rado graph has a realizer of each request outside any given finite set (`IsWeaklyRado.infinite_setOf_isRealizedBy`, and `IsRado.infinite_setOf_isRealizedBy` with unit `1`), and each level `n ≥ 1` is taken infinitely often (`infinite_setOf_level_eq`, for weakly Rado and for Rado graphs).
- There are countably many requests over a finite set (a `Countable` instance), also when the vertex set is not countable.
- For the main theorem, enumerate all requests and choose units step by step. At each step a finite set of vertices has final units. The next request, with its incoming labels multiplied by the inverses of the current units, is realized up to a unit by a vertex outside that set and outside the set of the request. The inverse of that unit becomes the final unit at the new vertex, and the units at the set of the request become final too. The limit scaling realizes every request exactly.

The correction of the incoming labels follows the README; Step 2 of the printed proof omits it.

`Rado.lean` gains the restriction, extension and countability of requests, three lemmas on rescaling incoming labels (`Request.scaleInc_congr`, `Request.scaleInc_one`, `Request.scaleInc_scaleInc`) next to the definition of `Request.scaleInc`, two lemmas on transporting a request between graphs with the same labels out of `v_ℓ(2)` (`Request.ofLabelTwoEq_rfl`, `Request.ofLabelTwoEq_ofLabelTwoEq`), the commutation of rescaling with that transport (`Request.scaleInc_ofLabelTwoEq`), and a pointer to the new file. It also states, next to `Request.isRealizedBy_scale_iff`, that equal requests have the same realizers (`Request.isRealizedBy_congr`) and the comparison of realization in a scaled graph solved for an arbitrary request there (`Request.isRealizedBy_ofLabelTwoEq_scale_iff`).


Quality pass:
- Q1 Mathlib duplicates: checked — no change; Mathlib has no decorated graphs or extension requests, and its general facts are called directly (`ZMod.unitsMap_surjective`, `exists_surjective_nat`, `Set.Infinite.exists_notMem_finset`, `monotone_nat_of_le_succ`).
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change; looked for other uses of `DecoratedGraph`, for a restriction or extension of `Request`, for lemmas on `Request.scaleInc` and `Request.ofLabelTwoEq`, and for open PRs mentioning decorated graphs or this roadmap, and found none. Repeated for `restrict_scaleInc`, `restrict_ofLabelTwoEq` and `IsRado.infinite_setOf_level_eq`: none on main, and no other open PR mentions decorated graphs.
- Q3 Hypotheses: declined — for the hypotheses kept below, neither a proof without the hypothesis nor a counterexample was found, except where a counterexample is given.
  - `Request.scaleInc_congr`: `h : ∀ s ∈ S, γ s = δ s`. declined — if `γ` and `δ` differ at some `s ∈ S`, the rescaled incoming labels can differ, but neither a proof without `h` nor a counterexample covering every modulus was found.
  - `Request.scaleInc_one`: the only explicit argument is the request `r`; there is no side hypothesis.
  - `Request.scaleInc_scaleInc`: the explicit arguments are the request `r` and the units `γ` and `δ`; there is no side hypothesis.
  - `Request.ofLabelTwoEq_rfl`: the only explicit argument is the request `r`; there is no side hypothesis.
  - `Request.ofLabelTwoEq_ofLabelTwoEq`: `h : Ψ.labelTwo = Φ.labelTwo` and `h' : Θ.labelTwo = Ψ.labelTwo`. Without `h` or without `h'` the corresponding transport is not defined.
  - `Request.scaleInc_ofLabelTwoEq`: `h : Ψ.labelTwo = Φ.labelTwo`. Without `h` the transport `r.ofLabelTwoEq h` is not defined. The unit `γ` is the scaling being commuted.
  - `Request.restrict`: `h : S ⊆ T`. Without `h` the restriction of a request over `T` to `S` is not defined.
  - `Request.restrict_rfl`: the only explicit argument is the request `r`; there is no side hypothesis.
  - `Request.restrict_restrict`: `hTU : T ⊆ U` and `hST : S ⊆ T`. Without `hTU` or without `hST` the corresponding restriction is not defined.
  - `Request.restrict_scaleInc`: `h : S ⊆ T`. Without `h` the restriction to `S` is not defined. The unit `γ` is the scaling being commuted.
  - `Request.restrict_ofLabelTwoEq`: `e : Ψ.labelTwo = Φ.labelTwo` and `h : S ⊆ T`. Without `e` the transport is not defined, and without `h` the restriction to `S` is not defined.
  - `Request.IsRealizedBy.restrict`: `hv : r.IsRealizedBy v γ` and `h : S ⊆ T`. Without `hv`, a vertex that does not realize `r` need not realize the restriction. Without `h` the restriction is not defined.
  - `Request.exists_restrict_eq`: `h : S ⊆ T`. Without `h` the restriction `r'.restrict h` is not defined.
  - `Request.exists_n_eq`: `hn : 1 ≤ n`. For `n = 0` no request has `r.n = n`, because every request has level at least `1` by `Request.one_le`.
  - `Request.isRealizedBy_scale_iff`: `hl : level v = r.n`. The right-hand side contains `ZMod.unitsMap (pow_dvd_pow ℓ hl.ge) (γ v)⁻¹`, so `hl` is part of the statement.
  - `Request.isRealizedBy_ofLabelTwoEq_scale_iff`: `hl : level v = r.n`. The right-hand side contains `ZMod.unitsMap (pow_dvd_pow ℓ hl.ge) (γ v)⁻¹`, so `hl` is part of the statement.
  - `Request.isRealizedBy_congr`: `h : r = r'` and `hγ : γ ≍ γ'`. Without `h`, distinct requests can have distinct realizers. Without `hγ`, one request realized up to one unit need not be realized up to a different unit.
  - `Request.infinite_setOf_realizes` (private): `hR`, that realization passes to restrictions, and `hex`, that every request is realized outside its finite set. Without `hex` the set of realizers can be empty. Without `hR` a realizer of an extension need not realize the restriction.
  - `IsWeaklyRado.infinite_setOf_isRealizedBy`: `hΦ : Φ.IsWeaklyRado`. Without `hΦ`, a graph whose labels between distinct finite vertices all vanish is not weakly Rado (`not_isWeaklyRado_of_label_eq_zero`), and a request need not have infinitely many realizers.
  - `IsRado.infinite_setOf_isRealizedBy`: `hΦ : Φ.IsRado`. Without `hΦ`, the same vanishing graph is not Rado, and a request need not have infinitely many exact realizers.
  - `IsWeaklyRado.infinite_setOf_level_eq`: `hΦ : Φ.IsWeaklyRado` and `hn : 1 ≤ n`. Without `hΦ`, the vanishing graph need not take level `1` infinitely often. For `n = 0`, every finite vertex has positive level (`level_pos`), so `{v | level v = 0}` is empty.
  - `IsRado.infinite_setOf_level_eq`: `hΦ : Φ.IsRado` and `hn : 1 ≤ n`. Without `hΦ`, the vanishing graph need not take level `1` infinitely often. For `n = 0`, `{v | level v = 0}` is empty by `level_pos`.
  - `IsWeaklyRado.exists_step` (private): `hΦ : Φ.IsWeaklyRado`. Without `hΦ`, the next request need not be realized outside the finite set already fixed.
  - `IsWeaklyRado.isRadoUpToScaling`: `[Countable V]` and `hΦ : Φ.IsWeaklyRado`. declined — without `[Countable V]` the enumeration of all requests is not available, and neither a proof without `[Countable V]` nor a counterexample was found. Without `hΦ`, a graph that is not weakly Rado is not Rado up to scaling, by `IsRadoUpToScaling.isWeaklyRado`.
  - `isRadoUpToScaling_iff_isWeaklyRado`: `[Countable V]`. declined — without `[Countable V]` the enumeration of all requests is not available, and neither a proof without `[Countable V]` nor a counterexample was found.
  - The section instance `[Fact ℓ.Prime]` is in scope for these declarations.
- Q4 Section variables: declined — not run.
- Q5 Proofs of at most 50 lines: checked — no change; every proof is under 40 lines, the longest being `IsWeaklyRado.isRadoUpToScaling`, whose inductive step is the private lemma `IsWeaklyRado.exists_step`.

This replaces https://github.com/TauCetiProject/TauCeti/pull/70166.

🤖 Prepared with Claude Code

<!--tauceti-target:v1 {"focus":"DecoratedRadoGroups","id":"isradouptoscaling-iff-isweaklyrado"}-->
