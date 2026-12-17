This PR proves the two Delsarte–Goethals–Seidel bounds of the `DelsarteTheoryOfCodesAndDesigns` roadmap, milestone 5.1 ("The Delsarte–Goethals–Seidel bounds"), with the README's statements unchanged: `TauCeti.multichoose_add_multichoose_le_card` (a spherical `2e`-design, `e ≥ 1`, on the unit sphere of an `n`-dimensional real inner product space has at least `C(n + e − 1, e) + C(n + e − 2, e − 1)` points) and `TauCeti.card_le_multichoose_add_multichoose` (a set of unit vectors whose distinct members have at most `s` inner products has at most `multichoose n s + multichoose n (s − 1)` points, with truncated subtraction: `C(n + s − 1, s) + C(n + s − 2, s − 1)` for `s ≥ 1`, and `2` for `s = 0`). It also adds the definitions they need, `polynomialsOfDegreeLE` and `IsSphericalDesign`, taken verbatim from the roadmap's `Suggested.lean`, which copies them from LatticePackingsAndPerfectForms 5.1. Neither definition existed in Tau Ceti or Mathlib. The PR also adds their basic API: a `FiniteDimensional` instance for `polynomialsOfDegreeLE E t` and `IsSphericalDesign.mono` (lowering the degree). This PR closes milestone 5.1. The rest of Layer 5 of the roadmap is not touched.

Proof sketch (the README's linear-algebra route):
1. `polynomialsOfDegreeLE E t` is the span of the powers `⟪a, ·⟫ ^ k` with `k ≤ t`. A homogeneous polynomial of degree `d` evaluated at linear forms `⟪aᵢ, ·⟫` lies in `polynomialsOfDegreeLE E d` (`eval_inner_mem_polynomialsOfDegreeLE`). The proof polarizes it with Tau Ceti's `MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule` for `S = univ`. That lemma gives both of the following. First, in the coordinates of any orthonormal basis, the space is Tau Ceti's `polynomialsDegLE ι t` (`polynomialsOfDegreeLE_eq_map`): one direction expands the powers, the other applies the lemma to each homogeneous component. Second, products add degrees in any real inner product space (`mul_mem_polynomialsOfDegreeLE`): apply the lemma to `X₀ ^ j X₁ ^ k`. The coordinate description gives `FiniteDimensional ℝ (polynomialsOfDegreeLE E t)` when `E` is finite-dimensional. The space of restrictions to the sphere is then finite-dimensional through Mathlib's `Module.Finite.map`.
2. Dimension on the sphere (`finrank_map_funLeft_polynomialsOfDegreeLE`). On the unit sphere, a polynomial of degree `≤ t` agrees with `h_t + h_(t−1)`: multiply each homogeneous component by a power of `normSq`. If such a sum vanishes on the sphere, comparing `x` with `−x` shows that both parts vanish there. Each part is then `0` by Tau Ceti's `MvPolynomial.IsHomogeneous.eq_zero_of_sphereEval_eq_zero`. The dimension is therefore `multichoose n t + multichoose n (t − 1)`, using `finrank_homogeneousSubmodule_eq_multichoose` and `homogeneousSubmodule_le_restrictTotalDegree`.
3. Design bound. Suppose `f` of degree `≤ e` vanishes on the design. Then `f²` has degree `≤ 2e` and average `0` on the design, so its integral over the sphere is `0`. The measure `toSphere` is open-positive, so `f = 0` on the sphere. Restriction to the design is therefore injective.
4. Absolute bound. For each `y`, the functions `x ↦ ∏_{a ∈ A, a ≠ 1} (⟪y, x⟫ − a)` have degree `≤ s` and are diagonal on `Y`, so they are linearly independent on the sphere.

Files:
- `TauCeti/Analysis/MvPolynomial/InnerProductSpace.lean` (200 lines): polynomial functions on an inner product space, with `polynomialsOfDegreeLE`, `eval_inner_mem_polynomialsOfDegreeLE`, `mul_mem_polynomialsOfDegreeLE`, `polynomialsOfDegreeLE_eq_map` and the `FiniteDimensional` instance.
- `TauCeti/Geometry/Euclidean/SphericalDesign.lean` (348 lines): the dimension count, spherical designs with `IsSphericalDesign.mono`, and the two bounds.

Roadmap: DelsarteTheoryOfCodesAndDesigns

<!--tauceti-target:v1 {"focus":"DelsarteTheoryOfCodesAndDesigns","id":"dgs-bounds"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I grepped Mathlib for spherical designs, for spans of powers of linear forms, and for polynomial functions on spheres and their dimension, and found none. The proofs reuse `Measure.toSphere` with its `IsOpenPosMeasure` instance, `integral_eq_zero_iff_of_nonneg`, `Continuous.ae_eq_iff_eq`, `inner_eq_one_iff_of_norm_eq_one`, `Submodule.finrank_sup_add_finrank_inf_eq` and `MvPolynomial.funext`. The finite-dimensionality of the restrictions to the sphere comes from Mathlib's `Module.Finite.map`, so this PR does not state a separate instance for it.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — the review found a re-proof of `MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree`, which is now used instead. I searched for `IsSphericalDesign`, for spans of `⟪a, x⟫ ^ k`, for evaluations of homogeneous polynomials at linear forms and for sphere-restriction dimension results, and found none. The PR reuses `polynomialsDegLE`, `mul_mem_polynomialsDegLE`, `finset_prod_mem_polynomialsDegLE`, `prod_inner_mem_polynomialsDegLE`, the polarization theorem `MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`, `normSq`, `sphereEval`, `IsHomogeneous.eq_zero_of_sphereEval_eq_zero`, `finrank_homogeneousSubmodule_eq_multichoose` and `homogeneousSubmodule_le_restrictTotalDegree`. The polarization step, which two proofs used to repeat, is now the single lemma `eval_inner_mem_polynomialsOfDegreeLE`. Open PRs on GitHub and on git.taucetiproject.org were screened on 2026-12-17 for `IsSphericalDesign`, `polynomialsOfDegreeLE`, `dgs-bounds` and "spherical design"; none covers this target.
- Q3 Hypotheses: changed — I dropped `[FiniteDimensional ℝ E]` from `mul_mem_polynomialsOfDegreeLE` (now proved by two-variable polarization) and `1 ≤ t` from the private `eq_zero_of_sphereEvalₗ_eq_zero`. I weakened `[Fintype σ]` to `[Finite σ]` in `eval_inner_mem_polynomialsOfDegreeLE`. `[NormedAddCommGroup E] [InnerProductSpace ℝ E]` are needed to state every declaration. Kept hypotheses, with counterexamples:
  - `polynomialsOfDegreeLE`, `polynomialsOfDegreeLE_def`, `polynomialsOfDegreeLE_mono`, `const_mem_polynomialsOfDegreeLE`: no hypotheses beyond the structure instances.
  - `inner_pow_mem_polynomialsOfDegreeLE`: `hk` fails for `k = 1`, `t = 0` on `ℝ`.
  - `continuous_of_mem_polynomialsOfDegreeLE`: `hf`: the indicator of `{0}` on `ℝ` is not continuous.
  - `eval_inner_mem_polynomialsOfDegreeLE`: `hp`: `p = X 0 ^ 2`, `d = 1`, `E = ℝ`, `a = 1` gives `x ↦ x²`, which is not of degree `≤ 1`.
  - `mul_mem_polynomialsOfDegreeLE`: `hf`: `f = x ↦ x²` with `s = 0`, and `g = 1` with `t = 0`, on `ℝ`. `hg` is symmetric.
  - `[Fintype ι]` in `polynomialsOfDegreeLE_eq_map`, `polynomialsOfDegreeLE_euclideanSpace` and the private `sphereEvalₗ`, `sphereEvalₗ_apply`, `map_polynomialsOfDegreeLE_eq`, `sphereEvalₗ_mul_normSq_pow` and `map_restrictTotalDegree_le` is needed to state them (`OrthonormalBasis`, `EuclideanSpace`).
  - The instance `FiniteDimensional ℝ (polynomialsOfDegreeLE E t)`: `[FiniteDimensional ℝ E]`: in `ℓ²` with `t = 1`, the functionals `⟪eᵢ, ·⟫` of an orthonormal sequence are linearly independent.
  - `eq_zero_of_sphereEvalₗ_eq_zero` (private): `[Nonempty ι]`: for `ι` empty, `E = 0` and `t = 0`, `p = 1` vanishes on the empty sphere. `hp`: `p = normSq − 1` in two variables, `t = 2`. `h`: `p = X 0`.
  - `card_le_multichoose_add_multichoose`:
    - `hY`: `Y = {1, 2, 3} ⊆ ℝ`, `A = {2, 3, 6}`, `s = 3` gives 3 points against the bound 2.
    - `hA`: the equilateral triangle in `ℝ²` with `A = {−1/2}` and `s = 0` gives 3 > 2.
    - `hYA`: the same triangle with `A = ∅`.
    - `[FiniteDimensional]`: an orthonormal pair in `ℓ²` with `A = {0}` and `s = 1` gives 2 > `multichoose 0 1 + multichoose 0 0 = 1`.
  - `IsSphericalDesign`, `isSphericalDesign_iff`: `[FiniteDimensional]`, `[MeasurableSpace]` and `[BorelSpace]` are needed to state `volume.toSphere`.
  - `IsSphericalDesign.mono`: `h`: `{e₁, −e₁}` in `ℝ²` is a `1`-design but not a `2`-design (`x₁²` averages `1` on it and `1/2` on the circle). `hX`: the statement needs a design.
  - `multichoose_add_multichoose_le_card`:
    - `he`: a single unit vector in `ℝ` is a `0`-design, against the bound 2.
    - `hY`: the statement needs a design.
    - `[FiniteDimensional]`, `[MeasurableSpace]` and `[BorelSpace]` are needed to state `volume`.
  - `finrank_map_funLeft_polynomialsOfDegreeLE`:
    - `[Nontrivial E]`: for `E = 0` and `t = 1` the dimension is 0 against 1.
    - `ht`: for `t = 0` on `ℝ` the dimension is 1 against 2.
    - `[FiniteDimensional]`: in `ℓ²` with `t = 1` the restricted space is infinite-dimensional, so its `finrank` is 0, against 1.

  Declined: `[FiniteDimensional ℝ E]` on `finrank_map_funLeft_polynomialsOfDegreeLE_le`. In infinite dimension the statement still holds, but only through `finrank = 0` of an infinite-dimensional space, and removing the hypothesis needs a separate infinite-dimensionality proof. Declined: `[Finite σ]` on `eval_inner_mem_polynomialsOfDegreeLE`. The statement also holds for infinitely many variables, since a polynomial involves finitely many of them, but the polarization theorem it uses needs finitely many variables, and removing the hypothesis needs a renaming argument.
- Q4 Section variables: checked — `[FiniteDimensional ℝ E]` enters the sphere section only after the private lemmas that do not use it. The `FiniteDimensional` instance on `polynomialsOfDegreeLE` takes it as its own binder. The measure-theoretic instances are confined to the `Design` section, and the absolute bound does not carry them. The unused-section-variable linter reports nothing.
- Q5 Proofs of at most 50 lines: checked — the longest proof is `card_le_multichoose_add_multichoose` at about 43 lines. The sphere dimension count is split into the private lemmas `map_restrictTotalDegree_le` and `eq_zero_of_sphereEvalₗ_eq_zero`, and the polarization step into `eval_inner_mem_polynomialsOfDegreeLE`.

Statements: both target theorems keep the `Suggested.lean` names, binders and statements. They live in `namespace TauCeti` instead of the roadmap's namespace. `polynomialsOfDegreeLE` and `IsSphericalDesign` are copied verbatim (`X.card` is written `#X`). The README's *Needs* line also lists `polynomialsOfDegreeLE` and `IsSphericalDesign` as LatticePackingsAndPerfectForms 5.1 material. Neither exists on `main`, so they are defined here in leaf files that the other roadmap can import.

References in the files: Delsarte–Goethals–Seidel, *Spherical codes and designs* (1977), and Boyvalenkov–Dragnev–Hardin–Saff–Stoyanova, *Universal upper and lower bounds on energy of spherical designs*, arXiv:1509.07837, §2.2, (6).

Verification: on a Linux runner, `lake build TauCeti.Analysis.MvPolynomial.InnerProductSpace` and `lake build TauCeti.Geometry.Euclidean.SphericalDesign` both succeed. Compiling both files with `lake env lean` gives no warnings. No other module imports either file. `#print axioms` on the main theorems gives only `propext`, `Classical.choice` and `Quot.sound`. `lake test` and `lake lint` were not run; CI runs them.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

