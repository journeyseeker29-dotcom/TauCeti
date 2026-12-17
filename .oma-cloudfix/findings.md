# Blocking review findings on PR #61820 (head b0882adc74a)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The roadmap targets 6.3 are public under their pinned names and no compatibility surface is added, but a general Hamming-distance lemma is hidden as `private` instead of being made public in the Hamming ball file.

- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:388` — `private theorem exists_hammingDist_eq` (every word has words at each distance `m ≤ n` when `α` is nontrivial) is general Hamming-space infrastructure that mentions only `hammingDist`; nothing in it depends on Krawtchouk polynomials or perfect codes, yet it is hidden in this file. _Fix:_ Move it, public, to `TauCeti/InformationTheory/Hamming/Ball.lean` next to `card_filter_hammingDist_eq`, using the orientation `hammingDist x c = m` (or `hammingDist c x`) that matches that file. Import it here.


### 🟡 documentation — request_changes  `claude/claude-opus-5-5`

Public declarations and the module are documented and the theorem docstrings match their statements. The module docstring's opening paragraph overclaims by stating the count of zeros without the hypotheses `t ≤ n` and `q ≥ 2`.

- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:29` — The module overview says unconditionally that 'there are at least `t` such indices among `1, …, n`'. This is false without `t ≤ n` (and `q ≥ 2`). With `q ≥ 2`, a perfect code of radius `t > n` is a single word, so at most `n < t` indices have a nonzero transform. _Fix:_ Add the hypotheses to the sentence, e.g. 'and that, when `t ≤ n` and `q ≥ 2`, there are at least `t` such indices among `1, …, n`'.


### 🟡 naming — request_changes  `claude/claude-opus-5-5`

Main theorem names match the roadmap-pinned targets (`sum_krawtchouk_eq_zero_of_isPerfect`, `card_lloyd_zeros_of_isPerfect`) and are in `TauCeti`; one public helper's name omits its equality conclusion.

- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:199` — `card_filter_hammingDist_le_of_isPerfectSet` proves `#{c ∈ C | hammingDist y c ≤ t} = 1`, but the name drops the `= 1` conclusion, so the trailing `_le_` reads as a `≤` bound on the card. _Fix:_ Rename to `card_filter_hammingDist_le_eq_one_of_isPerfectSet` and update its uses in `sum_krawtchouk_eq_zero_of_isPerfect`.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

`Krawtchouk/Lloyd.lean` contains six public Krawtchouk-kernel identities that have nothing to do with Lloyd, plus a generic Hamming-space existence helper. Move them to their existing homes; `Lloyd.lean` should keep only the perfect-code and Lloyd material.

- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:125` — Six public identities about the kernel `K_j(d(x, y))` are placed in the Lloyd file: `sum_krawtchouk_hammingDist_mul_pow_hammingDist`, `sum_filter_hammingDist_eq_krawtchouk`, `sum_filter_hammingDist_le_eq_krawtchouk`, `sum_krawtchouk_hammingDist_eq_zero`, `sum_range_krawtchouk_hammingDist` (l.243) and `sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero` (l.266). None mentions perfect codes. They only need `Krawtchouk.Basic`, `prod_ite_eq_pow_mul_pow_hammingDist` and `posSemidef_krawtchouk_hammingDist`, and they are broadly useful. _Fix:_ Move them, with their private helpers `sum_ite_mul_ite` and `sum_prod_mul_pow_hammingDist`, into `TauCeti/InformationTheory/Coding/Krawtchouk/Kernel.lean`, the existing file on the Krawtchouk kernel on Hamming space, and widen its module docstring. Alternatively, put them in a new `Krawtchouk/` sibling file that `Lloyd.lean` imports.
- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:386` — `exists_hammingDist_eq` (for `q ≥ 2`, every word has words at each distance `m ≤ n`) is a generic Hamming-space fact. It is hidden as `private` in the Lloyd file, and `private` does not fix placement. _Fix:_ Move it, as a public lemma, to `TauCeti/InformationTheory/Hamming/Ball.lean` next to `card_filter_hammingDist_eq`, which its proof uses.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

No proof relies on undocumented definitional equality and none exceeds 50 lines. Two pieces of reasoning are each proved twice inline instead of once as a lemma.

- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:262` — `sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero` writes the kernel matrix inline as `Matrix.of fun x y ↦ krawtchouk … (hammingDist x y)`, which duplicates the later private `kernelMat`. Its `hMv` fact, (K_k *ᵥ χ_C) x = ∑_{c∈C} K_k(d(x,c)), is proved again by `simp [kernelMat, mulVec, dotProduct, v, sum_ite_mem, this]` in the `hT` branch of `le_card_krawtchouk_transform_ne_zero_of_isPerfect`. The `hh` step in the same proof does the same calculation for `aeval adjOne P`. _Fix:_ Move `kernelMat` above this theorem and use it there. Add one lemma, e.g. `mulVec_indicator_apply : (M *ᵥ fun y ↦ if y ∈ C then 1 else 0) x = ∑ c ∈ C, M x c`, and use it for `hMv`, the `hT` branch and `hh`.
- `TauCeti/InformationTheory/Coding/Krawtchouk/Lloyd.lean:114` — The rewrite `(if a = e then 1 else W) = W + if a = e then 1 - W else 0`, followed by summing with `sum_ite_eq'`, is proved twice: once in `sum_ite_mul_ite` and again in the `s ∉ S` case of `hs` inside `sum_prod_mul_pow_hammingDist`. _Fix:_ Extract one private lemma for `∑ a, f a * (if a = e then 1 else W)`, or for the bare decomposition, and use it in both places.
