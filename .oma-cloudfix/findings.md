# Roadmap README, DelsarteTheoryOfCodesAndDesigns section 5.1

### 5.1 The Delsarte–Goethals–Seidel bounds

Let `E` be a real inner product space of dimension `n`. Prove

- `multichoose_add_multichoose_le_card`: for `e ≥ 1`, a spherical `2e`-design `Y` on the unit
  sphere (`IsSphericalDesign (2 * e) Y 1`) has `C(n + e − 1, e) + C(n + e − 2, e − 1) ≤ |Y|`;
- `card_le_multichoose_add_multichoose`: a set `Y` of unit vectors whose distinct members have
  inner products in a set of at most `s` reals has
  `|Y| ≤ C(n + s − 1, s) + C(n + s − 2, s − 1)` (read as `multichoose n s + multichoose n (s − 1)`)

(the first is the Delsarte–Goethals–Seidel bound, stated as `D(n, 2k)` in
Boyvalenkov–Dragnev–Hardin–Saff–Stoyanova, §2.2, (6), p. 4, with the authors' attribution; no
opened source proves either bound, and the route below is complete and differs from the
linear-programming proof of the original. (Proved here.))

Route. Fix an orthonormal basis (Mathlib `stdOrthonormalBasis`), so that `E` is
`EuclideanSpace ℝ (Fin n)`; for `n = 0` the unit sphere is empty and both claims are immediate.

1. *Polynomials.* `polynomialsOfDegreeLE E t` is the space of functions given by real polynomials
   of total degree at most `t` in the coordinates (LatticePackingsAndPerfectForms 5.1 plans this
   identification; its short proof is kept here): a power `⟪a, x⟫^k` expands into monomials of
   degree `k`, and conversely the coefficient vectors of `(∑_i a_i x_i)^k`, as `a` runs over `ℝⁿ`,
   span all homogeneous polynomials of degree `k`, since the monomial functions `a ↦ a^β` are
   independent. In particular products of functions of degrees `≤ s` and `≤ t` have degree
   `≤ s + t`.
2. *Dimension on the sphere.* On the unit sphere `∑_i x_i² = 1` (Tau Ceti
   `MvPolynomial.sphereEval_normSq`), so the restriction of a polynomial of degree `≤ t`, `t ≥ 1`,
   is that of `h_t + h_(t−1)` with `h_r` homogeneous of degree `r`. If `h_t + h_(t−1)` vanishes on
   the sphere, so does `h_t − h_(t−1)` (apply `x ↦ −x`), hence each part, and each part is `0` by
   Tau Ceti's `MvPolynomial.IsHomogeneous.eq_zero_of_sphereEval_eq_zero`. So the restrictions form a
   space of dimension `multichoose n t + multichoose n (t − 1)` (Tau Ceti
   `TauCeti.finrank_homogeneousSubmodule_eq_multichoose`).
3. *Design bound.* If `f` of degree `≤ e` vanishes on `Y`, then `f²` has degree `≤ 2e` and average
   `0` on `Y`, hence its average on the sphere is `0`. The normalised measure gives positive mass to
   every nonempty relatively open subset of the sphere (Mathlib
   `MeasureTheory.Measure.toSphere_apply'` expresses it through the Lebesgue measure of a cone, and
   `IsOpen.measure_pos`), and `f²` is continuous and nonnegative, so `f = 0` on the sphere.
   Restriction to `Y` is therefore injective on the space of step 2 with `t = e`.
4. *Absolute bound.* For `y ∈ Y` let `F_y(x) = ∏_(a ∈ A, a ≠ 1) (⟪x, y⟫ − a)/(1 − a)`, of degree at
   most `s`; it is `1` at `y` and `0` at the other points of `Y` (distinct unit vectors have inner
   product less than `1`). The `F_y` are independent on `Y`, so `|Y|` is at most the dimension of
   step 2 with `t = s` when `s ≥ 1`; for `s = 0`, `|Y| ≤ 1`.

**Checks.**
- Tight cases of the design bound: the regular pentagon in `ℝ²` is a `4`-design (exact moments)
  with `5 = C(3, 2) + C(2, 1)`; the equilateral triangle is a `2`-design with
  `3 = C(2, 1) + C(1, 0)`; the regular tetrahedron in `ℝ³` is a `2`-design with
  `4 = C(3, 1) + C(2, 0)`.
- Non-tight: the octahedron (the `6` points `±e_i` of `ℝ³`) is a `3`-design, not a `4`-design, and
  `6 ≥ 4`; the icosahedron is a `5`-design with `12 ≥ C(4, 2) + C(3, 1) = 9`.
- `n = 1`: the sphere is `{−1, 1}`, every design is `{−1, 1}`, and the bound is
  `multichoose 1 e + multichoose 1 (e − 1) = 2`.
- `e ≥ 1` is needed: a single unit vector is a `0`-design, while the formula at `e = 0` reads
  `multichoose n 0 + multichoose n 0 = 2` (natural subtraction).
- The dimension of step 2 was confirmed for `1 ≤ n ≤ 4`, `1 ≤ e ≤ 4` by the exact rank of the
  matrix of monomials of degree `≤ e` evaluated at rational points of the sphere.
- Absolute bound: the vertices of a regular simplex form a set with one inner product and
  `n + 1 = C(n, 1) + C(n − 1, 0)` points; the cross-polytope has inner products `0, −1` and
  `2n ≤ C(n + 1, 2) + n` points.

*Needs:* LatticePackingsAndPerfectForms 5.1 (`polynomialsOfDegreeLE`, `IsSphericalDesign`,
copied); Tau Ceti `MvPolynomial.sphereEval`, `MvPolynomial.sphereEval_normSq`,
`MvPolynomial.IsHomogeneous.eq_zero_of_sphereEval_eq_zero`,
`TauCeti.finrank_homogeneousSubmodule_eq_multichoose`; Mathlib `stdOrthonormalBasis`,
`MeasureTheory.Measure.toSphere_apply'`, `IsOpen.measure_pos`, `Nat.multichoose`.


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib
import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Delsarte theory of codes and designs: target signatures

**This file is not the roadmap.** The roadmap is `README.md`. This file states the roadmap's
headline theorems against the pinned Mathlib and Tau Ceti, each with `sorry`, together with the
definitions they need; every definition has a real body. Every headline theorem of the README is
statable at the pins and is stated here. The README's routes, remarks and Checks are not
restated.

Schemes are those of AssociationSchemes: a class function `rel : X → X → Fin (d + 1)` satisfying
`IsAssocScheme`, with a family `E` of primitive idempotents satisfying `IsPrimitiveIdempotents`,
the eigenmatrices `P = eigenmatrix rel E` and `Q = dualEigenmatrix rel E`, the Krein parameters
and inner distributions. These definitions, the Johnson scheme `johnsonRel` and the vectors
`containsVec` are copied verbatim from AssociationSchemes, which owns them; `lovaszTheta` is
copied verbatim from LovaszThetaFunction 1.1, `hahn` from SpecialFunctionsClebschGordan 4.1, and
`polynomialsOfDegreeLE` and `IsSphericalDesign` from LatticePackingsAndPerfectForms 5.1. The
multiplicity `m_j` of `E j` is its trace. Suprema of semidefinite and linear programs are stated
as `IsGreatest` or `IsLeast` facts, so that no junk value of `sSup` is used. The routes and remarks
of the README use declared theorems of the suppliers, among them AssociationSchemes'
`adjMat_eq_sum_and_eq_sum_adjMat` and `eigenmatrix_mul_dualEigenmatrix` (routes of Layer 1) and
LovaszThetaFunction's `lovaszTheta_mul_le` (a remark of Layer 1), which are not restated here.
-/

noncomputable section

open Finset Matrix

namespace TauCetiRoadmap.DelsarteTheoryOfCodesAndDesigns

section CopiedAssociationSchemes

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- 1.1 (copied verbatim from AssociationSchemes 1.1) A symmetric association scheme with `d`
classes, given by its class function: class `0` is the diagonal, every class is symmetric and
nonempty, and for all `i`, `j` the number of `z` with `rel x z = i` and `rel z y = j` depends
only on the class of `(x, y)`. -/
structure IsAssocScheme (rel : X → X → Fin (d + 1)) : Prop where
  rel_eq_zero_iff : ∀ x y, rel x y = 0 ↔ x = y
  rel_comm : ∀ x y, rel x y = rel y x
  exists_rel_eq : ∀ i, ∃ x y, rel x y = i
  card_eq : ∀ i j x y x' y', rel x y = rel x' y' →
```

# Suggested.lean (lines 140-160)

```lean

/-- 5.1 (copied verbatim from LatticePackingsAndPerfectForms 5.1) Polynomial functions of degree
`≤ t` on a real inner product space: the span of the powers `⟪a, ·⟫^k`, `k ≤ t`. -/
def polynomialsOfDegreeLE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t : ℕ) :
    Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {f | ∃ (a : E) (k : ℕ), k ≤ t ∧ f = fun x => ⟪a, x⟫_ℝ ^ k}

/-- 5.1 (copied verbatim from LatticePackingsAndPerfectForms 5.1) A finite nonempty set on the
sphere of radius `r` is a spherical `t`-design when every polynomial of degree `≤ t` has the same
average over the set and over the sphere, the latter for the normalized `toSphere` measure
transported to radius `r`. -/
def IsSphericalDesign (t : ℕ) (X : Finset E) (r : ℝ) : Prop :=
  X.Nonempty ∧ (∀ x ∈ X, ‖x‖ = r) ∧
    ∀ f ∈ polynomialsOfDegreeLE E t,
      (∑ x ∈ X, f x) / X.card =
        (∫ y, f (r • Subtype.val y) ∂((volume : Measure E).toSphere)) /
          ((volume : Measure E).toSphere).real Set.univ

end CopiedSphericalDesigns

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
```

# Suggested.lean (lines 364-392)

```lean
/-! ## Layer 5: designs and few-distance sets on the sphere -/

section Sphere

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- 5.1 **The Delsarte–Goethals–Seidel lower bound.** For `e ≥ 1`, a spherical `2e`-design on the
unit sphere of a real inner product space of dimension `n` has at least
`C(n + e − 1, e) + C(n + e − 2, e − 1)` points. -/
theorem multichoose_add_multichoose_le_card {e : ℕ} (he : 1 ≤ e) {Y : Finset E}
    (hY : IsSphericalDesign (2 * e) Y 1) :
    (Module.finrank ℝ E).multichoose e + (Module.finrank ℝ E).multichoose (e - 1) ≤ #Y := by
  sorry

omit [MeasurableSpace E] [BorelSpace E] in
/-- 5.1 **The absolute bound for few-distance sets.** A set of unit vectors in a real inner
product space of dimension `n` whose distinct members have at most `s` inner products has at most
`C(n + s − 1, s) + C(n + s − 2, s − 1)` points. -/
theorem card_le_multichoose_add_multichoose {s : ℕ} {Y : Finset E} (hY : ∀ y ∈ Y, ‖y‖ = 1)
    {A : Finset ℝ} (hA : #A ≤ s) (hYA : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ⟪x, y⟫_ℝ ∈ A) :
    #Y ≤ (Module.finrank ℝ E).multichoose s + (Module.finrank ℝ E).multichoose (s - 1) := by
  sorry

end Sphere

end TauCetiRoadmap.DelsarteTheoryOfCodesAndDesigns
```
