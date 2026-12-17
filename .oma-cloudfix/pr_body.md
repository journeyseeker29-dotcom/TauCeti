This PR proves Lloyd's theorem for perfect codes in the Hamming scheme `H(n, q)`, both statements of target 6.3 of the `DistanceRegularGraphsCodesAndPolygons` roadmap README ("Lloyd's theorem for Hamming codes": `sum_krawtchouk_eq_zero_of_isPerfect` and `card_lloyd_zeros_of_isPerfect`, after [BCN, Corollary 2.5.4 and Proposition 2.5.5, p. 56]). The theorems are in the new file `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean` (333 lines). The general identities they need are added to the existing files `TauCeti/InformationTheory/Coding/Krawtchouk/Kernel.lean` (+184 lines) and `TauCeti/InformationTheory/Hamming/Ball.lean` (+15 lines).

- `TauCeti.sum_krawtchouk_eq_zero_of_isPerfect`: for a perfect code `C` of radius `t` and `j ≥ 1` with nonzero Krawtchouk transform `∑_i A_i K_j(i)`, the Lloyd polynomial `∑_(i ≤ t) K_i` vanishes at `j`.
- `TauCeti.le_card_krawtchouk_transform_ne_zero_of_isPerfect` and `TauCeti.card_lloyd_zeros_of_isPerfect`: for `t ≤ n` and `q ≥ 2`, at least `t` indices `1 ≤ j ≤ n` have nonzero transform, so the Lloyd polynomial has at least `t` zeros among `1, …, n`.
- In `Lloyd.lean` also: `isPerfectSet_hammingRel_iff` and `card_filter_hammingDist_le_eq_one_of_isPerfectSet` (every word is within distance `t` of exactly one codeword).
- In `Krawtchouk/Kernel.lean` (module docstring widened to "The Krawtchouk kernel on Hamming space"), the public Krawtchouk-kernel identities:
  - the generating identity `sum_krawtchouk_hammingDist_mul_pow_hammingDist`, `∑_z K_j(d(x, z)) W^(d(z, y)) = (1 + (q - 1)W)^(n - j) (1 - W)^j K_j(d(x, y))`;
  - the sphere and ball actions `sum_filter_hammingDist_eq_krawtchouk` and `sum_filter_hammingDist_le_eq_krawtchouk`, `∑_(d(z, y) = i) K_j(d(x, z)) = K_i(j) K_j(d(x, y))`;
  - zero row sums in positive degree, `sum_krawtchouk_hammingDist_eq_zero`;
  - `sum_range_krawtchouk_hammingDist`, `∑_k K_k(d(x, y)) = q^n δ_xy`;
  - `sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero`: the projection `∑_(c ∈ C) K_k(d(x, c))` vanishes when the transform does (from `posSemidef_krawtchouk_hammingDist`).
- In `Hamming/Ball.lean`: `exists_hammingDist_eq`, which says that over at least two letters every word has words at each distance `m ≤ n` from it.

Proof sketch. The matrix `(K_j(d(x, y)))` is `q^n E_j`, but no idempotent API is needed. Every identity in `Kernel.lean` comes from the coordinate expansion `krawtchouk_hammingDist_eq_sum` and the generating function `coeff_krawtchouk_generating`. Each word lies in exactly one ball, so summing the ball identity over pairs of codewords gives `Ψ_t(j) · ∑_(x, y ∈ C) K_j(d(x, y)) = ∑_(x ∈ C) ∑_z K_j(d(x, z)) = 0` for `j ≥ 1`; this is the first statement. For the count we follow the README's route. If only `s < t` indices `j ≥ 1` had a nonzero transform, let `P` be the monic polynomial of degree `s` with roots `K_1(j)` at those indices. The vector `h = P(A) χ_C` (`A` the Hamming-graph adjacency matrix) then has every positive-degree projection zero, so it is constant. But walk counting makes `h` positive at a word at distance `s` from a codeword and zero at a word at distance `s + 1 ≤ t`.

Adaptations to `Suggested.lean`. Main has no `BoundsOnCodes.IsPerfect`, so the hypothesis is the existing `IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C`. `isPerfectSet_hammingRel_iff` shows it is exactly the Suggested predicate `∀ y, ∃! c, c ∈ C ∧ hammingDist y c ≤ t`. `BoundsOnCodes.distanceDistribution C i` is main's `C.distanceDistribution i`. `sum_krawtchouk_eq_zero_of_isPerfect` drops the Suggested hypotheses `[Nontrivial α]` and `j ≤ n`: both are unused, and `j ≤ n` already follows from the nonzero transform. The theorem is therefore stronger than the pin, not weaker. `card_lloyd_zeros_of_isPerfect` keeps its full Suggested conclusion; its first conjunct is also its own declaration.

What remains of milestone 6: the scheme-level statement 6.2, `Scheme.IsPerfectSet.sum_eigenmatrix_eq_zero`. Its statement needs the primitive idempotents, eigenmatrices `P`/`Q` and inner distributions of AssociationSchemes 2.1 and 4.1, none of which is on main yet. `IsPerfectCode` with its link (6.1) is already on main (`SimpleGraph.IsDistanceRegular.isPerfectCode_iff`, `card_mul_sum_sphereCount`).

Roadmap: DistanceRegularGraphsCodesAndPolygons

<!--tauceti-target:v1 {"focus":"DistanceRegularGraphsCodesAndPolygons","id":"lloyd-theorem"}-->

Quality pass:
- Q1 Mathlib duplicates: checked, no change. The pinned Mathlib has no Krawtchouk polynomials, no Lloyd theorem and no perfect codes (grep for `rawtchouk`, `Lloyd`, `perfect code` over `Mathlib/`), and no lemma for words at a given Hamming distance (grep for `hammingDist` with `∃`). The generic steps reuse Mathlib: `Fintype.prod_sum`, `prod_one_add`, `powerset_card_disjiUnion`, `PosSemidef.dotProduct_mulVec_zero_iff`, `aeval_eq_sum_range`, `monic_prod_X_sub_C`, `natDegree_finsetProd_X_sub_C_eq_card`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked, no change. I listed every `krawtchouk` theorem in `TauCeti/` (Krawtchouk/Basic, Kernel, MacWilliams, Bounds/Delsarte, Analysis/SpecialFunctions/Krawtchouk, WignerSmallD). I looked for sphere and ball sums of the kernel, row sums, `∑_k K_k`, perfect-code predicates for codes and words at a given distance, and found none (the nearest name, `exists_hammingDist_eq_hammingMinDist`, is about pairs of codewords). The PR reuses `IsPerfectSet`, `hammingRel`, `distanceDistribution` with `sum_distanceDistribution_nsmul`, `posSemidef_krawtchouk_hammingDist`, `card_filter_hammingDist_eq`, `hammingDist_update_eq_one`/`_add_one`, `prod_ite_eq_pow_mul_pow_hammingDist` and `Matrix.dotProduct_indicator_one`. The last one computes `(M *ᵥ χ_C) x = ∑_(c ∈ C) M x c` at all three places that need it. The private `adjOne` is an integer matrix. It is not `adjMat hammingRel 1`, which is real-valued, and whose class `1 : Fin (n + 1)` is `0` when `n = 0`. Open PRs were screened by the lead on 2026-12-17.
- Q3 Hypotheses: changed. In `sum_krawtchouk_eq_zero_of_isPerfect`, `[Nontrivial α]` and `j ≤ n` are dropped and `[DecidableEq ι]` is replaced by `classical`. Every declaration's instance arguments include `[Fintype ι]`, `[Fintype α]` and `[DecidableEq α]` where its statement uses them, to state `Fintype.card ι`, `Fintype.card α` and `hammingDist`. `[DecidableEq ι]` appears only where the statement sums or multiplies matrices over the words `ι → α`, which needs `Fintype (ι → α)`. The other arguments are below, by file.
  - `Kernel.lean`:
    - Private `sum_mul_ite_eq`, `sum_ite_mul_ite` and `sum_prod_mul_pow_hammingDist`, and public `sum_krawtchouk_hammingDist_mul_pow_hammingDist`: `[CommRing R]` is needed for `1 - W`, `q - 1` and the commutative product. These have no other hypotheses.
    - `sum_filter_hammingDist_eq_krawtchouk`, `sum_filter_hammingDist_le_eq_krawtchouk` and `sum_range_krawtchouk_hammingDist` have no hypotheses. `sum_range_krawtchouk_hammingDist` uses `classical` and does not take `[DecidableEq ι]`.
    - `sum_krawtchouk_hammingDist_eq_zero`: `hj : 1 ≤ j` kept (for `j = 0` the sum is `q^n ≠ 0`).
    - `sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero`: `hC` kept (`C = {x}`, `k = 0` gives `1`). It takes no `[DecidableEq ι]`.
  - `Ball.lean`, `exists_hammingDist_eq`: `[Finite α]` replaces `[Fintype α]` (omitted), which the statement does not use. `[Nontrivial α]` kept (for `q = 1`, `n = m = 1` the only word is at distance `0`). `hm : m ≤ n` kept (no distance above `n`). `[DecidableEq ι]` omitted.
  - `Lloyd.lean`:
    - `isPerfectSet_hammingRel_iff` has no hypotheses and omits `[Fintype α]`.
    - `card_filter_hammingDist_le_eq_one_of_isPerfectSet`: `hC` kept (`C = ∅` gives `0`); omits `[Fintype α]`.
    - Private `sum_distanceDistribution_mul_krawtchouk` has no hypotheses.
    - `sum_krawtchouk_eq_zero_of_isPerfect`: `hC` kept (false for `C = {00}` in `H(2, 2)`, `t = 0`, `j = 1`: transform `2`, `Ψ_0(1) = 1`). `hj : 1 ≤ j` kept (false for `n = 0`, `C` a single word, `t = j = 0`: transform `1`, `Ψ_0(0) = 1`). `htr` kept (false for the repetition code `{000, 111}`, `t = 1`, `j = 1`: `Ψ_1(1) = 2`).
    - Private `kernelMat`, `adjOne`, `kernelMat_mul_adjOne`, `kernelMat_mul_aeval_adjOne` and `adjOne_pow_apply_nonneg` have no hypotheses. All but the two definitions use `[DecidableEq ι]` for the matrix products.
    - Private `adjOne_pow_apply_eq_zero`: `m < d(x, y)` kept (`m = 0`, `x = y` gives `1`).
    - Private `adjOne_pow_apply_pos`: `d(x, y) = m` kept (`m = 1`, `x = y` gives `0`).
    - Private `aeval_adjOne_apply_eq_zero`: `deg P < d(x, y)` kept (`P = 1`, `x = y` gives `1`).
    - Private `aeval_adjOne_apply_pos`: `P.Monic` kept (`P = 0`, `x = y` gives `0`); `d(x, y) = deg P` kept (`P = X`, `x = y` gives `0`).
    - Private `pow_mul_eq_sum_of_kernelMat_mulVec_eq_zero`: `hproj` kept (the indicator of one word of `H(1, 2)` gives `2 ≠ 1`).
    - Private `exists_sum_aeval_adjOne_apply_pos_and_eq_zero` keeps all of its hypotheses:
      - `[Nontrivial α]`: for `q = 1`, `n = t = 1`, `C` the single word and `P = 1`, no value is `0`.
      - `hC`: for `C = ∅`, no value is positive.
      - `hPm`: for `P = 0`, no value is positive.
      - `hPt : deg P < t`: for `t = 0`, `C` all words and `P = 1`, every value is `1`. For degree `t`, the word at distance `deg P + 1` can be inside another ball.
      - `ht : t ≤ n`: for `n = 0`, `t = 1` and `P = 1`, the only value is `1`.
    - `le_card_krawtchouk_transform_ne_zero_of_isPerfect` and `card_lloyd_zeros_of_isPerfect` keep all of their hypotheses:
      - `[Nontrivial α]`: false for `q = 1`, `n = t = 1` and `C` the single word, where the only transform is `K_1(0) = 0`.
      - `ht : t ≤ n`: false for a single word of `H(1, 2)` with `t = 2`.
      - `hC`: false for `C = ∅` with `t = n = 1`.
- Q4 Section variables: checked. `Kernel.lean` declares `{ι α} [Fintype ι] [Fintype α] [DecidableEq α]` after `posSemidef_krawtchouk_hammingDist`, and `[DecidableEq ι]` only in `section Generating`. `Lloyd.lean` has `[DecidableEq ι]` in `section Walks` and on the two helpers that use it. `omit` is used on `isPerfectSet_hammingRel_iff` and `card_filter_hammingDist_le_eq_one_of_isPerfectSet` (`[Fintype α]`), and in `Ball.lean` on `exists_hammingDist_eq` (`[DecidableEq ι] [Fintype α]`). The build shows no unused-instance warning.
- Q5 Proofs of at most 50 lines: changed. The count proof was 65 lines. I split it into the private lemmas `pow_mul_eq_sum_of_kernelMat_mulVec_eq_zero` (a vector whose positive-degree projections vanish is constant) and `exists_sum_aeval_adjOne_apply_pos_and_eq_zero` (the walk-counting step). The decomposition `(if a = e then 1 else W) = W + [a = e](1 - W)` was proved twice; it is now the private lemma `sum_mul_ite_eq`. The longest proof is now about 33 lines.

Verification: `lake build` completes with no errors or warnings on a Linux runner for `TauCeti.InformationTheory.Coding.Krawtchouk.Lloyd`, `TauCeti.InformationTheory.Coding.Krawtchouk.Kernel` and `TauCeti.InformationTheory.Hamming.Ball`, and for every module that imports them: `TauCeti.Combinatorics.AssociationScheme.Hamming`, `TauCeti.InformationTheory.Coding.Bounds.Delsarte` and `TauCeti.InformationTheory.Coding.Bounds.GilbertVarshamov`. `#print axioms` gives only `[propext, Classical.choice, Quot.sound]` for `sum_krawtchouk_eq_zero_of_isPerfect`, `le_card_krawtchouk_transform_ne_zero_of_isPerfect`, `card_lloyd_zeros_of_isPerfect`, `sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero`, `sum_range_krawtchouk_hammingDist` and `exists_hammingDist_eq`. I did not run `lake test` or `lake lint`; they are left to CI.


🤖 Generated with [Claude Code](https://claude.com/claude-code)

