# Blocking review findings on PR #61673 (head e03c79c8fdb)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

The public API is missing two characteristic pieces: a `FiniteDimensional` instance for `polynomialsOfDegreeLE E t` itself (only its restriction to the sphere has one), and a monotonicity-in-degree lemma for `IsSphericalDesign`. The rest of the surface is minimal, bodies are hidden behind `(rfl)`/`Iff.rfl` restatements, and the private helpers are specific to these proofs.

- `TauCeti/Analysis/MvPolynomial/InnerProductSpace.lean:181` — `polynomialsOfDegreeLE E t` has no `FiniteDimensional` instance. The only one in the PR is on its image restricted to the sphere (`SphericalDesign.lean:178`). The sibling `polynomialsDegLE` has one (`PolynomialSpace.lean:292`), and the roadmap's API line asks for it: 'Polynomial functions of degree at most t form a finite-dimensional space'. _Fix:_ Add `instance [FiniteDimensional ℝ E] (t : ℕ) : FiniteDimensional ℝ (polynomialsOfDegreeLE E t)`, proved by rewriting with `polynomialsOfDegreeLE_eq_map (stdOrthonormalBasis ℝ E)` and `infer_instance`. Then derive the sphere instance from it with `Submodule.map`.
- `TauCeti/Geometry/Euclidean/SphericalDesign.lean:276` — `IsSphericalDesign` has only the unfolding lemma `isSphericalDesign_iff`. Lowering the degree is the basic operation in scope, and its lemma is missing even though `polynomialsOfDegreeLE_mono` makes it a one-liner. The roadmap lists 'Spherical designs are preserved by … lowering degree' as API, so downstream users will have to unfold the definition to get it. _Fix:_ Add `theorem IsSphericalDesign.mono {s t} (h : s ≤ t) (hX : IsSphericalDesign t X r) : IsSphericalDesign s X r`. Its proof is `hX.2.2 f (polynomialsOfDegreeLE_mono h hf)`, keeping the first two components of `hX`.


### 🟡 attribution — request_changes  `claude/claude-opus-5-5`

The Delsarte–Goethals–Seidel paper is credited in both files, but the Boyvalenkov et al. reference in SphericalDesign.lean names a different paper from the one that states the bound as D(n, 2k) in §2.2, (6).

- `TauCeti/Geometry/Euclidean/SphericalDesign.lean:55` — The reference names 'Universal lower bounds for potential energy of spherical codes, Constr. Approx. 44 (2016), §2.2, (6)'. The §2.2, (6) statement of the DGS bound (D(n, 2k)) is in their other paper, 'Universal upper and lower bounds on energy of spherical designs'. The current citation sends readers to the wrong source. _Fix:_ Replace it with: P. Boyvalenkov, P. Dragnev, D. Hardin, E. Saff and M. Stoyanova, *Universal upper and lower bounds on energy of spherical designs*, arXiv:1509.07837, §2.2, (6), p. 4.


### 🟡 documentation — request_changes  `claude/claude-opus-5-5`

Both files and all public declarations have docstrings, but three docstrings give the binomial bound `C(n+s-1,s)+C(n+s-2,s-1)`, which at degree 0 is stronger than the stated `multichoose` bound with natural-number subtraction.

- `TauCeti/Geometry/Euclidean/SphericalDesign.lean:227` — The `card_le_multichoose_add_multichoose` docstring (and the module docstring at line 33) claims at most `C(n+s-1,s)+C(n+s-2,s-1)` points. At `s = 0` that is 1, but the statement only proves `multichoose n 0 + multichoose n (0-1) = 2`, so the docstring promises more than the theorem. _Fix:_ Limit the binomial formula to `s ≥ 1` and note that `s = 0` gives the weaker bound 2, or write the bound as `multichoose n s + multichoose n (s - 1)` with truncated subtraction.
- `TauCeti/Geometry/Euclidean/SphericalDesign.lean:178` — The `finrank_map_funLeft_polynomialsOfDegreeLE_le` docstring gives the bound `C(n+t-1,t)+C(n+t-2,t-1)`, and the Main results entry (line 45) says it is "valid for every `t`". At `t = 0` the formula gives 1, but the proved bound is 2. _Fix:_ Say that for `t = 0` the bound is `2`, or state it with `multichoose` and truncated `t - 1`, and drop or qualify "valid for every `t`" at line 45.


### 🟡 proof-quality — request_changes  `claude/claude-opus-5-5`

The same polarization argument appears twice in `InnerProductSpace.lean`: the full-space side condition is discharged ad hoc each time, and the map-through-span step is repeated. That hides a reusable fact; the remaining proofs are robust and readable.

- `TauCeti/Analysis/MvPolynomial/InnerProductSpace.lean:107` — The density side condition for `span_sum_smul_X_pow_eq_homogeneousSubmodule` with `S = Set.univ` is proved inline with `fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x trivial`. The same inline proof appears again in `polynomialsOfDegreeLE_eq_map` (line ~167). Both places then repeat `mem_map_of_mem` → `map_span` → `span_le` to send the powers of linear forms into `polynomialsOfDegreeLE`. _Fix:_ Add a lemma `span_range_sum_smul_X_pow_eq_homogeneousSubmodule` for an infinite field and `S = univ`, alongside the existing polarization theorem. Better still, add one lemma stating that a polynomial `p` in `homogeneousSubmodule (Fin m) ℝ d`, evaluated at linear forms `⟪aᵢ, ·⟫`, lies in `polynomialsOfDegreeLE E d`. Then use it in both `inner_pow_mul_inner_pow_mem_polynomialsOfDegreeLE` and `polynomialsOfDegreeLE_eq_map`.


### 🟡 reuse — request_changes  `claude/claude-opus-5-5`

The new definitions and both bounds are new material and reuse the existing polynomial, polarization and sphere API, but one local step re-proves an existing Tau Ceti lemma.

- `TauCeti/Geometry/Euclidean/SphericalDesign.lean:217` — The local `hle` in `finrank_map_funLeft_polynomialsOfDegreeLE` (`homogeneousSubmodule _ ℝ d ≤ restrictTotalDegree _ ℝ t` for `d ≤ t`) re-proves `TauCeti.homogeneousSubmodule_le_restrictTotalDegree` with the same proof body. _Fix:_ Delete `hle` and close with `exact Submodule.finrank_mono (Submodule.map_mono (sup_le (homogeneousSubmodule_le_restrictTotalDegree _ ℝ le_rfl) (homogeneousSubmodule_le_restrictTotalDegree _ ℝ (by omega))))`, importing `TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree` if it is not already imported transitively.
