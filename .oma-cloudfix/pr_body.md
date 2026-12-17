This PR adds the signless bottom `σ(G)` and the bipartiteness ratio `β(G)` of a finite simple graph with their basic API, and proves Trevisan's dual Cheeger inequality `σ(G) / 2 ≤ β(G) ≤ √(2 σ(G))`. Together these close sections 8.1 ("The signless bottom and the bipartiteness ratio") and 8.2 ("The dual Cheeger inequality", `signlessBottom_div_two_le_bipartitenessRatio`) of the `LaplacianEigenvaluesOfGraphs` roadmap README. That leaves nothing open in Layer 8.

Roadmap: LaplacianEigenvaluesOfGraphs

<!--tauceti-target:v1 {"focus":"LaplacianEigenvaluesOfGraphs","id":"dual-cheeger"}-->

New file: `TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/DualCheeger.lean` (398 lines). It sits next to the existing signless Laplacian `SimpleGraph.signlessLapMatrix` (`Signless/Basic.lean`) and reuses it: `D + A` is written `G.signlessLapMatrix ℝ`, which is `G.degMatrix ℝ + G.adjMatrix ℝ` by `signlessLapMatrix_def`.

Changed files: `TauCeti/Combinatorics/SimpleGraph/LapMatrix/QuadraticForm.lean` gets the general degree-matrix facts next to `dotProduct_mulVec_degMatrix_self`:
- `sum_sum_ite_adj_sq_add_sq`: the sum of `u x² + u y²` over ordered adjacent pairs is `2 uᵀ D u`, over a commutative semiring.
- `dotProduct_degMatrix_mulVec_nonneg`: `0 ≤ xᵀ D x` over a linearly ordered ring. `posSemidef_degMatrix` is derived from it.
- `one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset`: `𝟙ᵀ D 𝟙 = 2 #E` over a non-associative semiring. It mirrors `one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset` in `AdjMatrix/Basic.lean`.
- `one_dotProduct_degMatrix_mulVec_one_pos`: `0 < 𝟙ᵀ D 𝟙` for `G ≠ ⊥` over a strict ordered semiring, derived from the identity.

`QuadraticForm.lean` now also imports `Mathlib.Combinatorics.SimpleGraph.DegreeSum` privately, for `sum_degrees_eq_twice_card_edges`. That module was already in its import closure through `Dart/Basic` and `Density`.

`TauCeti/Combinatorics/SimpleGraph/LapMatrix/Signless/Basic.lean` gets the signless counterparts next to `dotProduct_mulVec_signlessLapMatrix_self`: `sum_sum_ite_adj_add_sq` (commutative semiring) and `dotProduct_signlessLapMatrix_mulVec_nonneg` (linearly ordered ring). `posSemidef_signlessLapMatrix` is now derived from the latter. Both module docstrings list the new lemmas. `DualCheeger.lean` uses them and needs no new import, since `Signless/Basic.lean` already imports `QuadraticForm` publicly.

Public declarations in `DualCheeger.lean`, all in `namespace SimpleGraph`, so `G.signlessBottom` and `G.bipartitenessRatio` work as dot notation:
- `signlessBottom`, `signlessBottom_def`, `signlessBottom_nonneg`, `signlessBottom_le_div`, `signlessBottom_mul_le` (`σ xᵀDx ≤ xᵀ(D+A)x` for every `x`), `le_signlessBottom` (for `G ≠ ⊥`, every `c` with `c xᵀDx ≤ xᵀ(D+A)x` for all `x` is `≤ σ`), `signlessBottom_bot`
- `bipartitenessRatio`, `bipartitenessRatio_def`, `bipartitenessRatio_nonneg`, `le_bipartitenessRatio`, `bipartitenessRatio_bot`
- `bipartitenessRatio_mul_le`: the co-area bound `2 β ∑ᵥ d(v)|z v| ≤ ∑_{u~v} |z u + z v|` for every real `z`, so `β` is also the infimum of its ratio over all real vectors. `bipartitenessRatio_le_div` is the quotient form.
- `signlessBottom_div_two_le_bipartitenessRatio`: the dual Cheeger inequality

Proof sketch.

Lower bound: a vector `y` with entries in `{-1, 0, 1}` has `yᵀDy = ∑ d(v)|y v|`. Since `|y u + y v| ≤ 2`, also `(y u + y v)² ≤ 2|y u + y v|`. So `σ ∑ d|y| ≤ yᵀ(D+A)y ≤ ∑_E |y u + y v|`.

Upper bound: Trevisan rounds at a random threshold `t` with `t²` uniform. We replace that with a discrete co-area argument.
- By strong induction on the support of a real `z`, peel the smallest nonzero `|z v|` = `m` off every entry: `z = z' + m · sign z`. Then both `|z u + z v|` and `|z v|` split exactly, as the `z'` term plus `m` times the `sign z` term.
- The private lemma `abs_add_eq_abs_add_sub_sign` proves this split. It resolves the three absolute values with `abs_cases` and substitutes the signs, after which every case is linear.
- The ternary vector `sign z` satisfies the bound by definition of `β`, and `z'` has smaller support. This gives `2 β ∑ d|z| ≤ ∑_{u~v}|z u + z v|` for every real `z`.
- Apply the bound to `z v = x v |x v|`, which has `∑ d|z| = xᵀDx`. Combine it with `(a|a| + b|b|)² ≤ (a+b)²(|a|+|b|)²`, Cauchy–Schwarz over ordered adjacent pairs (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`) and `(|a|+|b|)² ≤ 2(a²+b²)`. This gives `β² xᵀDx ≤ 2 xᵀ(D+A)x`, hence `β²/2 ≤ σ`.

Without edges both sides are `0` (`*_bot`). With an edge, the all-ones vector shows that both infima range over a nonempty set. For `σ` this is `one_dotProduct_degMatrix_mulVec_one_pos`.

Sources: L. Trevisan, *Lecture Notes on Graph Partitioning, Expanders and Spectral Methods*, §6.1 and Lemma 6.1; L. Trevisan, *Max cut and the smallest eigenvalue* (arXiv:0806.1978). Both are cited in the module docstring. The peeling induction follows the co-area proof `TauCeti.WeightedGraph.two_mul_cheegerConstant_mul_sum_le_sum_sum_mul_abs_sub` already in Tau Ceti, adapted from the positive values of a vector to `|z|` and sign vectors. The Implementation notes of the module docstring credit it too.

Deviations from `Suggested.lean`. The names and statements are kept. Differences:
- The namespace is `SimpleGraph` instead of the roadmap-only `TauCetiRoadmap.LaplacianEigenvaluesOfGraphs`, following the neighbouring files and the naming rubric.
- The body of `signlessBottom` writes `G.signlessLapMatrix ℝ` for `G.degMatrix ℝ + G.adjMatrix ℝ`. The two are definitionally equal (`signlessLapMatrix_def` is `rfl`), so this reuses the existing API.
- `bipartitenessRatio` drops the unused `[DecidableEq V]` binder.

None of this changes a statement, so it is not a roadmap correction.

Quality pass:
- Q1 Mathlib duplicates: checked — no change.
  - I searched `Mathlib/Combinatorics/SimpleGraph` (AdjMatrix, LapMatrix) and `Mathlib/Analysis/Matrix` for a signless Rayleigh quotient, a bipartiteness ratio, and the identity `(a|a| + b|b|)² ≤ (a+b)²(|a|+|b|)²`. None exists.
  - I searched `Mathlib/LinearAlgebra/Matrix/PosDef.lean` and `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean` for positive semidefiniteness of the degree matrix. None exists. `Matrix.PosSemidef.diagonal` needs a `StarOrderedRing`, which a linearly ordered ring with trivial star need not be, so `posSemidef_degMatrix` follows `posSemidef_signlessLapMatrix` instead.
  - I searched `Mathlib/Combinatorics/SimpleGraph` for the degree form at the all-ones vector (`degMatrix` with `*ᵥ 1` or `card_edgeFinset`). None exists. The handshake lemma `sum_degrees_eq_twice_card_edges` is reused for it.
  - Other reused results: `isHermitian_degMatrix`, `PosSemidef.of_dotProduct_mulVec_nonneg`, `PosSemidef.dotProduct_mulVec_nonneg`, `dotProduct_mulVec_degMatrix`, `degMatrix_mulVec_apply`, `edgeFinset_nonempty`, `Real.sign_apply_eq`, `Real.iInf_nonneg`, `Real.iInf_of_isEmpty`, `ciInf_le`, `le_ciInf`, `abs_cases` and `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — changed.
  - I grepped `TauCeti/` for `signlessBottom`, `bipartiteness`, `Trevisan`, "dual Cheeger", `posSemidef_degMatrix`, degree-matrix nonnegativity, the degree form at the all-ones vector and sums of `|z u + z v|`. None exists. Open PRs were screened by the lead (2026-12-17).
  - The quadratic-form facts are general infrastructure, so they are public in their canonical files:
    - in `LapMatrix/QuadraticForm.lean`: `sum_sum_ite_adj_sq_add_sq`, `dotProduct_degMatrix_mulVec_nonneg`, `posSemidef_degMatrix`, `one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset` and `one_dotProduct_degMatrix_mulVec_one_pos`. The last one was a private real-valued lemma in `DualCheeger.lean` and is now public and stated over a strict ordered semiring.
    - in `LapMatrix/Signless/Basic.lean`: `sum_sum_ite_adj_add_sq` and `dotProduct_signlessLapMatrix_mulVec_nonneg`.
  - Every remaining private helper is new.
  - The existing signless API is reused: `signlessLapMatrix`, `posSemidef_signlessLapMatrix`, `dotProduct_mulVec_signlessLapMatrix_self`, `dotProduct_mulVec_degMatrix_self` and `sum_sum_ite_adj_eq_sum_edgeFinset`.
- Q3 Hypotheses: changed. `bipartitenessRatio_le_div` lost its `{-1, 0, 1}` hypothesis, because the co-area bound proves it for every real vector. Every hypothesis and instance argument of every added declaration is listed below.
  - Instances.
    - `[Fintype V]` is needed by every declaration in the three files: the sums and the matrix products are finite.
    - `[DecidableRel G.Adj]` is needed by every declaration except the pure real lemmas, for `degree`, `degMatrix` and `if G.Adj`. `*_bot` take an arbitrary `[DecidableRel (⊥ : SimpleGraph V).Adj]`, the most general form.
    - `[DecidableEq V]` is needed exactly by the declarations that mention `degMatrix` or `signlessLapMatrix`, which are diagonal matrices: `posSemidef_degMatrix`, `dotProduct_degMatrix_mulVec_nonneg`, `sum_sum_ite_adj_sq_add_sq`, `one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset`, `one_dotProduct_degMatrix_mulVec_one_pos`, `sum_sum_ite_adj_add_sq`, `dotProduct_signlessLapMatrix_mulVec_nonneg`, `signlessBottom`, `signlessBottom_def`, `signlessBottom_nonneg`, `signlessBottom_le_div`, `signlessBottom_mul_le`, `le_signlessBottom`, `signlessBottom_bot`, `signlessBottom_div_two_le_bipartitenessRatio`, and the private `bipartitenessRatio_sq_mul_le`.
    - `[DecidableEq V]` is `omit`ted on `bipartitenessRatio`, `bipartitenessRatio_def`, `bipartitenessRatio_nonneg`, `le_bipartitenessRatio`, `bipartitenessRatio_bot`, `bipartitenessRatio_mul_le` (which uses `classical` internally), `bipartitenessRatio_le_div` and the private `sum_sum_ite_adj_abs_add_nonneg`, `sum_degree_mul_abs_nonneg` and `bipartitenessRatio_mul_le_sign`.
    - `abs_add_eq_abs_add_sub_sign` and `sq_mul_abs_add_mul_abs_le` are about reals and take no instance argument.
  - `posSemidef_degMatrix`.
    - `[Ring R]` and `[StarRing R]` are needed to state `Matrix.PosSemidef`.
    - `[TrivialStar R]` is kept because without it the form can be negative. Take `ℚ(√2)` ordered inside `ℝ` with the conjugation `√2 ↦ -√2` as star, `K₂`, and `x = (√2, 0)`. Then `star x ⬝ᵥ D x = -2`.
    - `[LinearOrder R]` with `[IsOrderedRing R]` is kept because a partial order is not enough. `ℤ[X]` ordered by `p ≤ q ↔ q - p ∈ ℕ` is an ordered ring with trivial star, but for `K₂` and `x = (X, 0)` the form is `X²`, which is not `≥ 0`.
  - `dotProduct_degMatrix_mulVec_nonneg` and `dotProduct_signlessLapMatrix_mulVec_nonneg`: `[LinearOrder R]` with `[IsOrderedRing R]`, by the same `ℤ[X]` example (for `K₂` and `x = (X, 0)` both forms are `X²`). No star is needed. `posSemidef_signlessLapMatrix` keeps `[TrivialStar R]` by the `ℚ(√2)` example (the form is `-2` there too).
  - `sum_sum_ite_adj_sq_add_sq`, `sum_sum_ite_adj_add_sq`: only `[CommSemiring R]`, the setting of `dotProduct_mulVec_degMatrix_self`.
  - `one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset`: only `[NonAssocSemiring R]`, the setting of `degMatrix_mulVec_apply` and of its adjacency counterpart. It has no hypothesis.
  - `one_dotProduct_degMatrix_mulVec_one_pos`.
    - `[Semiring R] [PartialOrder R] [IsStrictOrderedRing R]`: strictness cannot be weakened to `[IsOrderedRing R]`. The zero ring with its only order is an ordered semiring, and in it `0 < 2 #E` fails.
    - `hG : G ≠ ⊥`: for `G = ⊥` the form is `0`.
  - `signlessBottom_le_div` `hx`: for `K₃` and `x = 0` the right side is `0/0 = 0`, but `σ(K₃) = 1/2`.
  - `bipartitenessRatio_le_div` `hpos`: for `K₃` and `z = 0` the right side is `0/0 = 0`, but `β(K₃) ≥ σ(K₃)/2 = 1/4 > 0`.
  - `le_signlessBottom` and `le_bipartitenessRatio` `hG : G ≠ ⊥`: for `G = ⊥` and `c = 1` the hypothesis `h` holds, since every form is `0`, but `σ = β = 0 < 1`.
  - `abs_add_eq_abs_add_sub_sign` `ha`: for `a = 2`, `b = 0`, `m = 3` the left side is `2`, but the right side is `|2 - 3| + 3 = 4`. `hb` is the symmetric case: `a = 0`, `b = 2`, `m = 3`.
  - No hypothesis on `signlessBottom_mul_le`, `bipartitenessRatio_mul_le`, `bipartitenessRatio_mul_le_sign` (which is stated for `sign ∘ z`), the `*_nonneg` lemmas, `sum_sum_ite_adj_add_sq`, `sum_sum_ite_adj_sq_add_sq`, `sq_mul_abs_add_mul_abs_le`, `bipartitenessRatio_sq_mul_le` or the main theorem.
- Q4 Section variables: checked — no change.
  - The `variable` line of `DualCheeger.lean` carries `[DecidableEq V]`, and I `omit` it on every declaration about `bipartitenessRatio` alone.
  - `variable {G} in` is used where `G` is implicit, including `one_dotProduct_degMatrix_mulVec_one_pos`, whose `G` is fixed by `hG`.
  - Pure real lemmas mention no section variable.
  - The new lemmas of `QuadraticForm.lean` and `Signless/Basic.lean` sit after the existing `variable [DecidableEq V]`, which all of them need.
  - All three modules compile without unused-variable warnings.
- Q5 Proofs of at most 50 lines: checked — changed.
  - The longest proofs are `bipartitenessRatio_mul_le` (about 42 lines), `bipartitenessRatio_sq_mul_le` (about 36) and the main theorem (27).
  - `abs_add_eq_abs_add_sub_sign` is now 18 lines. It no longer has nine hand-written sign cases with positional `rw`s after `norm_num`. One uniform script resolves the three absolute values with `abs_cases`, substitutes the signs and closes every case with `linarith`.
  - The pointwise identities, the ordered-pair sums and the squared upper bound are factored into private lemmas. Positivity of `𝟙ᵀ D 𝟙` is now derived from the identity `𝟙ᵀ D 𝟙 = 2 #E`.

Verification:
- Each of these builds with no errors and no warnings: `lake build TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm`, `lake build TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.DualCheeger`, and the modules that import `QuadraticForm` or `Signless.Basic` (`LapMatrix.Cut`, `LapMatrix.LargestEigenvalue`, `LapMatrix.NodalDomain`, `LapMatrix.Eigenvalues`, `AdjMatrix.MotzkinStraus`, `LapMatrix.Signless.Kernel`, `Spectrum`, `Charpoly.Sum`).
- `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for `signlessBottom_div_two_le_bipartitenessRatio`, `bipartitenessRatio_mul_le`, `bipartitenessRatio_le_div`, `le_signlessBottom`, `le_bipartitenessRatio`, `signlessBottom_mul_le`, `signlessBottom_bot`, `bipartitenessRatio_bot`, `posSemidef_degMatrix`, `dotProduct_degMatrix_mulVec_nonneg`, `one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset`, `one_dotProduct_degMatrix_mulVec_one_pos`, `sum_sum_ite_adj_sq_add_sq`, `sum_sum_ite_adj_add_sq`, `dotProduct_signlessLapMatrix_mulVec_nonneg` and `posSemidef_signlessLapMatrix`.
- These are local checks. `lake test` and `lake lint` were not run and are left to CI.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

