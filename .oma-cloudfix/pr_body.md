This PR proves the two Delsarte–Goethals–Seidel bounds of the `DelsarteTheoryOfCodesAndDesigns` roadmap, milestone 5.1 ("The Delsarte–Goethals–Seidel bounds"), with the README's statements unchanged: `TauCeti.multichoose_add_multichoose_le_card` (a spherical `2e`-design, `e ≥ 1`, on the unit sphere of an `n`-dimensional real inner product space has at least `C(n + e − 1, e) + C(n + e − 2, e − 1)` points) and `TauCeti.card_le_multichoose_add_multichoose` (a set of unit vectors whose distinct members have at most `s` inner products has at most `C(n + s − 1, s) + C(n + s − 2, s − 1)` points). It also adds the definitions they need, `polynomialsOfDegreeLE` and `IsSphericalDesign`, taken verbatim from the roadmap's `Suggested.lean`, which copies them from LatticePackingsAndPerfectForms 5.1. Neither definition existed in Tau Ceti or Mathlib. This PR closes milestone 5.1. The rest of Layer 5 of the roadmap is not touched.

Proof sketch (the README's linear-algebra route):
1. `polynomialsOfDegreeLE E t`, the span of the powers `⟪a, ·⟫ ^ k` with `k ≤ t`, is identified in the coordinates of any orthonormal basis with Tau Ceti's `polynomialsDegLE ι t` (`polynomialsOfDegreeLE_eq_map`). One direction expands the powers. The other polarizes each homogeneous component with Tau Ceti's `MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`. Products add degrees in any real inner product space (`mul_mem_polynomialsOfDegreeLE`): polarize `X₀ ^ j X₁ ^ k` in two variables.
2. Dimension on the sphere (`finrank_map_funLeft_polynomialsOfDegreeLE`). On the unit sphere, a polynomial of degree `≤ t` agrees with `h_t + h_(t−1)`: multiply each homogeneous component by a power of `normSq`. If such a sum vanishes on the sphere, comparing `x` with `−x` shows that both parts vanish there. Each part is then `0` by Tau Ceti's `MvPolynomial.IsHomogeneous.eq_zero_of_sphereEval_eq_zero`. The dimension is therefore `multichoose n t + multichoose n (t − 1)`, using `finrank_homogeneousSubmodule_eq_multichoose`.
3. Design bound. Suppose `f` of degree `≤ e` vanishes on the design. Then `f²` has degree `≤ 2e` and average `0` on the design, so its integral over the sphere is `0`. The measure `toSphere` is open-positive, so `f = 0` on the sphere. Restriction to the design is therefore injective.
4. Absolute bound. For each `y`, the functions `x ↦ ∏_{a ∈ A, a ≠ 1} (⟪y, x⟫ − a)` have degree `≤ s` and are diagonal on `Y`, so they are linearly independent on the sphere.

Files: `TauCeti/Analysis/MvPolynomial/InnerProductSpace.lean` (polynomial functions on an inner product space, 194 lines) and `TauCeti/Geometry/Euclidean/SphericalDesign.lean` (the dimension count, spherical designs and the two bounds, about 345 lines).

Roadmap: DelsarteTheoryOfCodesAndDesigns

<!--tauceti-target:v1 {"focus":"DelsarteTheoryOfCodesAndDesigns","id":"dgs-bounds"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I grepped Mathlib for spherical designs, for spans of powers of linear forms, and for polynomial functions on spheres and their dimension, and found none. The proofs reuse `Measure.toSphere` with its `IsOpenPosMeasure` instance, `integral_eq_zero_iff_of_nonneg`, `Continuous.ae_eq_iff_eq`, `inner_eq_one_iff_of_norm_eq_one` and `Submodule.finrank_sup_add_finrank_inf_eq`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. I searched for `IsSphericalDesign`, for spans of `⟪a, x⟫ ^ k` and for sphere-restriction dimension results, and found none. The PR reuses `polynomialsDegLE`, `mul_mem_polynomialsDegLE`, `finset_prod_mem_polynomialsDegLE`, `prod_inner_mem_polynomialsDegLE`, the polarization theorem `MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`, `normSq`, `sphereEval`, `IsHomogeneous.eq_zero_of_sphereEval_eq_zero` and `finrank_homogeneousSubmodule_eq_multichoose`. Open PRs on GitHub and on git.taucetiproject.org were screened on 2026-12-17 for `IsSphericalDesign`, `polynomialsOfDegreeLE`, `dgs-bounds` and "spherical design"; none covers this target.
- Q3 Hypotheses: changed — I dropped `[FiniteDimensional ℝ E]` from `mul_mem_polynomialsOfDegreeLE` (now proved by two-variable polarization) and `1 ≤ t` from the private `eq_zero_of_sphereEvalₗ_eq_zero`. Kept hypotheses, with counterexamples:
  - `card_le_multichoose_add_multichoose`:
    - `hY`: `Y = {1, 2, 3} ⊆ ℝ`, `A = {2, 3, 6}`, `s = 3` gives 3 points against the bound 2.
    - `hA`: the equilateral triangle in `ℝ²` with `A = {−1/2}` and `s = 0` gives 3 > 2.
    - `hYA`: the same triangle with `A = ∅`.
    - `[FiniteDimensional]`: an orthonormal pair in `ℓ²` with `A = {0}` and `s = 1` gives 2 > `multichoose 0 1 + multichoose 0 0 = 1`.
  - `multichoose_add_multichoose_le_card`:
    - `he`: a single unit vector in `ℝ` is a `0`-design, against the bound 2.
    - `hY`: the statement needs a design.
    - `[FiniteDimensional]`, `[MeasurableSpace]` and `[BorelSpace]` are needed to state `volume`.
  - `finrank_map_funLeft_polynomialsOfDegreeLE`:
    - `[Nontrivial E]`: for `E = 0` and `t = 1` the dimension is 0 against 1.
    - `ht`: for `t = 0` on `ℝ` the dimension is 1 against 2.
    - `[FiniteDimensional]`: in `ℓ²` with `t = 1` the restricted space is infinite-dimensional, so its `finrank` is 0, against 1.
  - The `FiniteDimensional` instance on the restricted space: `ℓ²`, `t = 1`.
  - `inner_pow_mem_polynomialsOfDegreeLE`: `hk` fails for `k = 1`, `t = 0` on `ℝ`.
  - `[Fintype ι]` in `polynomialsOfDegreeLE_eq_map` and `polynomialsOfDegreeLE_euclideanSpace` is needed to state the theorems.

  Declined: `[FiniteDimensional ℝ E]` on `finrank_map_funLeft_polynomialsOfDegreeLE_le`. In infinite dimension the statement still holds, but only through `finrank = 0` of an infinite-dimensional space, and removing the hypothesis needs a separate infinite-dimensionality proof.
- Q4 Section variables: checked — `[FiniteDimensional ℝ E]` enters the sphere section only after the private lemmas that do not use it. The measure-theoretic instances are confined to the `Design` section, and the absolute bound does not carry them. The unused-section-variable linter reports nothing.
- Q5 Proofs of at most 50 lines: checked — the longest proof is `card_le_multichoose_add_multichoose` at about 43 lines. The sphere dimension count is split into the private lemmas `map_restrictTotalDegree_le` and `eq_zero_of_sphereEvalₗ_eq_zero`.

Statements: both target theorems keep the `Suggested.lean` names, binders and statements. They live in `namespace TauCeti` instead of the roadmap's namespace. `polynomialsOfDegreeLE` and `IsSphericalDesign` are copied verbatim (`X.card` is written `#X`). The README's *Needs* line also lists `polynomialsOfDegreeLE` and `IsSphericalDesign` as LatticePackingsAndPerfectForms 5.1 material. Neither exists on `main`, so they are defined here in leaf files that the other roadmap can import.

Verification: on a Linux runner, I ran `lake build TauCeti.Analysis.MvPolynomial.InnerProductSpace TauCeti.Geometry.Euclidean.SphericalDesign`, which succeeded, and compiled both files with `lake env lean` with no warnings. `#print axioms` on the main theorems gives only `propext`, `Classical.choice` and `Quot.sound`. `lake test` and `lake lint` were not run; CI runs them.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

