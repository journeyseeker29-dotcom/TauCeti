# Roadmap README, DistanceRegularGraphsCodesAndPolygons section 6.2 and 6.3

### 6.2 Lloyd's theorem

- **Lloyd's theorem** (`Scheme.IsPerfectSet.sum_eigenmatrix_eq_zero`). If `Y` is `I`-perfect
  with inner distribution `a`, then `∑_(i∈I) P_(ji) = 0` for every `j ≠ 0` with `(aQ)_j ≠ 0`
  [BCN, Corollary 2.5.4, p. 56].

**Suggested proof:** perfection says `(∑_(i∈I) A_i) χ_Y = 𝟙` for the characteristic vector
`χ_Y`. Apply `E_j`, `j ≠ 0`: since `E_j 𝟙 = 0` and `E_j A_i = P_(ji) E_j` (AssociationSchemes
2.1), this gives `(∑_(i∈I) P_(ji)) E_j χ_Y = 0`. Finally `E_j χ_Y ≠ 0` exactly when
`(aQ)_j ≠ 0`, by the equality case of Delsarte's inequalities, AssociationSchemes 4.1. This route
needs neither `0 ∈ I` nor Proposition 2.5.3 of [BCN, p. 55], through which [BCN] argues.

**Checks.**
- The cube, `{000, 111}`, `I = {0, 1}`: `a = (1, 0, 0, 1)`, `(aQ)_2 = 3 + 3 = 6 ≠ 0`, and
  `P_(20) + P_(21) = 1 + (−1) = 0`.
- The theorem holds for all `66` pairs `(I, Y)` with `Y` an `I`-perfect set in the cube, all `8`
  in `C_7`, all `11` in the Petersen graph and all `10` in `H(2, 3)`, including sets with
  `0 ∉ I`.
- Negative control: `j = 0` always has `(aQ)_0 = |Y| ≠ 0`, and `∑_(i∈I) P_(0i) = ∑_(i∈I) v_i > 0`;
  this is why `j ≠ 0` is assumed.

*Needs:* 6.1; AssociationSchemes 2.1 and 4.1.


### 6.3 Lloyd's theorem for Hamming codes

- **Lloyd's theorem for Hamming codes** (`sum_krawtchouk_eq_zero_of_isPerfect`). For a perfect
  code of radius `t` in `H(n, q)`, `q ≥ 2`, and `1 ≤ j ≤ n` with `∑_i A_i K_j(i) ≠ 0` (the
  Krawtchouk transform of the distance distribution), the Lloyd polynomial `∑_(i≤t) K_i`
  vanishes at `j` [BCN, Corollary 2.5.4, p. 56]. [Godsil, §11.7, Theorem 7.2, p. 210] states
  Lloyd's theorem for completely regular codes, in the form that the characteristic polynomial
  of the quotient divides that of the graph.
- **The zeros of the Lloyd polynomial** (`card_lloyd_zeros_of_isPerfect`). For a perfect code of
  radius `t ≤ n` in `H(n, q)`, `q ≥ 2`, at least `t` indices `1 ≤ j ≤ n` have nonzero transform;
  hence the Lloyd polynomial has at least `t` zeros among `1, …, n`, and since it has degree `t`
  these are all its zeros [BCN, Proposition 2.5.5 (ii) and Remark (i), p. 56].

**Suggested proof:** 6.2 for the Hamming scheme of DelsarteTheoryOfCodesAndDesigns 2.1, whose
primitive idempotents have `P_(ij) = Q_(ij) = K_j(i)`, with `I = {0, …, t}`; the inner
distribution is `A_i/|C|`, and a perfect code of radius `t` in the sense of BoundsOnCodes 1.2 is
an `I`-perfect set. For the count, suppose only `s < t` indices `j ≥ 1` have `E_j χ_C ≠ 0`. The
eigenvalues `θ_j = (q − 1)n − qj` are distinct, so a polynomial `g` of degree `s` vanishing at
those `s` eigenvalues makes `g(A) χ_C = g(θ_0) E_0 χ_C` a constant vector. By 2.3 and 4.1,
`g(A) = ∑_(i≤s) c_i A_i` with `c_s ≠ 0`. A word at distance `s` from its nearest codeword gives
the entry `c_s`, and a word at distance `s + 1 ≤ t` from its nearest codeword gives `0` (both exist
since `t ≤ n`); so `c_s = 0`, a contradiction. The first statement then puts a zero of the Lloyd
polynomial at each of these at least `t` indices. [BCN] argues instead through the rank of the
outer distribution matrix.

**Checks.**
- The binary Hamming code, `n = 7`, `t = 1`: the distance distribution is
  `(16, 0, 0, 112, 112, 0, 0, 16)` and its transform `(256, 0, 0, 0, 1792, 0, 0, 0)`; the Lloyd
  polynomial `1 + K_1(j) = 8 − 2j` vanishes at `j = 4`, the only `j ≥ 1` with nonzero transform.
- The repetition code `{000, 111}`, `t = 1`: transform `(4, 0, 12, 0)`, and `1 + K_1(2) = 0`.
- The zeros `j ≥ 1` of the Lloyd polynomial: `8`, `12`, `16` for `n = 23`, `q = 2`, `t = 3` (the
  binary Golay code); `6`, `9` for `n = 11`, `q = 3`, `t = 2` (the ternary Golay code); `9` for
  `n = 13`, `q = 3`, `t = 1` (the ternary Hamming code).
- Negative control: `j = 0` has transform `|C|² = 256` for the Hamming code, and
  `∑_(i≤t) K_i(0) = 8` is the ball size; this is why `1 ≤ j` is assumed.
- Zeros and nonzero transforms agree: `{2, 4}` for the repetition code of length `5`, `t = 2`;
  `{3}` for the ternary Hamming code of length `4`; `{1, 2, 3}` for a single word in `H(3, 2)`,
  `t = 3`.
- Negative control for the count: a single word of `H(1, 2)` is a perfect code of radius `t = 2`,
  but there is only the index `j = 1`; this is why `t ≤ n` is assumed.

*Needs:* 2.3, 4.1, 6.2; DelsarteTheoryOfCodesAndDesigns 2.1; BoundsOnCodes 1.2 and 5.1
(definitions); Tau Ceti `TauCeti.krawtchouk`.


# Suggested.lean (header, lines 1-45)

```lean
module

public import Mathlib
public import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Distance-regular graphs, perfect codes and generalized polygons: suggested statements

This file is not the roadmap: the roadmap is `README.md`, and this file is not an exhaustive
checklist. It states, against the pinned Mathlib and Tau Ceti and each with `sorry`, the headlines
of the README that carry a Lean name, each with every conclusion the README attaches to it,
together with the definitions their statements need. The README's other targets (the bound on
the number of points in 1.3, the remarks on degree two in 3.4) are stated there in prose with
their proof routes.

Conventions (README, Conventions): a symmetric association scheme with `d` classes is a class
function `rel : X → X → Fin (d + 1)` satisfying `IsAssocScheme`, with a family `E` of primitive
idempotents satisfying `IsPrimitiveIdempotents`; eigenmatrices, intersection numbers and Krein
parameters are the explicit formulas of AssociationSchemes. A distance-regular graph is
`IsDistanceRegular G`. The intersection numbers `b_i`, `a_i`, `c_i` of a graph are the largest
counts over the pairs of vertices at distance `i`, without choice. A generalized `m`-gon is a
connected bipartite graph of diameter `m` and extended girth `2m`; its points and lines are the
two colour classes of a `Coloring Bool`.

Results consumed from other roadmaps are not restated (README, Scope and ownership). The
definitions of other roadmaps that the statements need are verbatim local copies, each in a
section labelled with its owner and section: the sorted adjacency eigenvalues of
SpectralGraphBounds 1.1 (as GraphSpectra copies them), the adjacency spectrum and the Hamming and
Johnson graphs with their `DecidableRel` instances of GraphSpectra 1.2, 2.3 and 2.4, the schemes,
idempotents, eigenmatrices, intersection numbers, Krein parameters, inner distributions and
distance-regular graphs of AssociationSchemes 1.1, 1.2, 2.1, 2.3, 3.1, 4.1 and 6.2, the cometric
schemes of DelsarteTheoryOfCodesAndDesigns 4.1, the Moore number of StronglyRegularAndMooreGraphs
3.1, the perfect codes and distance distributions of BoundsOnCodes 1.2 and 5.1, and the designs
and incidence graphs of StronglyRegularGraphsAndDesigns 5.1 and 5.3.

Names: the theorems called `IsDistanceRegular.…` and `IsSRGWith.…` are declared here in the
namespace `SimpleGraph` of this file, while the predicates are
`AssociationSchemes.IsDistanceRegular` (the local copy) and Mathlib's `SimpleGraph.IsSRGWith`;
so `hG.card_adj_dist` does not resolve by dot notation in this file. In the library each theorem
is to live in the namespace of its predicate, `IsDistanceRegular` where AssociationSchemes places
it and `SimpleGraph.IsSRGWith`, where dot notation works.
-/

@[expose] public section

```

# Suggested.lean (lines 613-689)

```lean
/-! ## Layer 6: perfect codes and Lloyd's theorem -/

namespace Scheme

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
  {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

variable (rel) in
/-- A set `Y` is **`I`-perfect** when every point is in a class of `I` with exactly one point
of `Y`. -/
def IsPerfectSet (I : Finset (Fin (d + 1))) (Y : Finset X) : Prop :=
  ∀ x, ∃! y, y ∈ Y ∧ rel y x ∈ I

/-- **Sphere packing in a scheme** (README 6.1). `|Y| ∑_(i ∈ I) v_i = |X|` for an
`I`-perfect set `Y`. -/
theorem IsPerfectSet.card_mul_sum_valency (h : IsAssocScheme rel) {I : Finset (Fin (d + 1))}
    {Y : Finset X} (hY : IsPerfectSet rel I Y) :
    (#Y : ℝ) * ∑ i ∈ I, valency rel i = Fintype.card X := by
  sorry

/-- **Lloyd's theorem** (README 6.2). If `Y` is `I`-perfect with inner distribution `a`, then
`∑_(i ∈ I) P_(ji) = 0` for every `j ≠ 0` with `(aQ)_j ≠ 0`. -/
theorem IsPerfectSet.sum_eigenmatrix_eq_zero (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {I : Finset (Fin (d + 1))} {Y : Finset X}
    (hY : IsPerfectSet rel I Y) {j : Fin (d + 1)} (hj : j ≠ 0)
    (haQ : ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j ≠ 0) :
    ∑ i ∈ I, eigenmatrix rel E j i = 0 := by
  sorry

end Scheme

/-- **Lloyd's theorem for Hamming codes** (README 6.3). For a perfect code of radius `t` in
`H(n, q)`, `q ≥ 2`, and `1 ≤ j ≤ n` with nonzero Krawtchouk transform
`∑_i A_i K_j(i) ≠ 0` of its distance distribution, the Lloyd polynomial `∑_(i ≤ t) K_i`
vanishes at `j`. -/
theorem sum_krawtchouk_eq_zero_of_isPerfect {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nontrivial α] {C : Finset (ι → α)} {t : ℕ}
    (hC : BoundsOnCodes.IsPerfect (C : Set (ι → α)) t) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ Fintype.card ι)
    (htr : ∑ i ∈ range (Fintype.card ι + 1), (BoundsOnCodes.distanceDistribution C i : ℤ) *
      TauCeti.krawtchouk (Fintype.card α) (Fintype.card ι) j i ≠ 0) :
    ∑ i ∈ range (t + 1), TauCeti.krawtchouk (Fintype.card α) (Fintype.card ι) i j = 0 := by
  sorry

/-- **The zeros of the Lloyd polynomial** (README 6.3). For a perfect code of radius `t ≤ n` in
`H(n, q)`, `q ≥ 2`, at least `t` indices `1 ≤ j ≤ n` have nonzero Krawtchouk transform of the
distance distribution, and the Lloyd polynomial `∑_(i ≤ t) K_i` has at least `t` zeros among
`1, …, n`. -/
theorem card_lloyd_zeros_of_isPerfect {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nontrivial α] {C : Finset (ι → α)} {t : ℕ}
    (hC : BoundsOnCodes.IsPerfect (C : Set (ι → α)) t) (ht : t ≤ Fintype.card ι) :
    t ≤ #{j ∈ Icc 1 (Fintype.card ι) | ∑ i ∈ range (Fintype.card ι + 1),
        (BoundsOnCodes.distanceDistribution C i : ℤ) *
          TauCeti.krawtchouk (Fintype.card α) (Fintype.card ι) j i ≠ 0} ∧
      t ≤ #{j ∈ Icc 1 (Fintype.card ι) | ∑ i ∈ range (t + 1),
        TauCeti.krawtchouk (Fintype.card α) (Fintype.card ι) i j = 0} := by
  sorry

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- A set `C` of vertices is an **`e`-perfect code** when every vertex is within extended
distance `e` of exactly one element of `C`. -/
def IsPerfectCode (e : ℕ) (C : Finset V) : Prop :=
  ∀ x, ∃! c, c ∈ C ∧ G.edist c x ≤ e

variable {G}

/-- **Perfect codes in distance-regular graphs** (README 6.1). In a distance-regular graph an
`e`-perfect code is a `{0, …, e}`-perfect set of the distance scheme, and
`|C| ∑_(i ≤ e) k_i = |V|`. -/
theorem IsDistanceRegular.isPerfectCode_iff (hG : IsDistanceRegular G) {e : ℕ} {C : Finset V} :
    (G.IsPerfectCode e C ↔ Scheme.IsPerfectSet (distRel G) {i | (i : ℕ) ≤ e} C) ∧
      (G.IsPerfectCode e C → #C * ∑ i ∈ range (e + 1), G.sphereCount i = Fintype.card V) := by
  sorry

```

# Suggested.lean (lines 233-250)

```lean
/-! ## Local copy: BoundsOnCodes, §§1.2 and 5.1 -/

namespace BoundsOnCodes

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- 1.2 A set of words is a perfect code of radius `t` when every word lies within distance `t`
of exactly one of its words. -/
def IsPerfect (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∀ y : ι → α, ∃! c, c ∈ C ∧ hammingDist y c ≤ t

/-- 5.1 The (unnormalized) distance distribution of a code: the number of ordered pairs of words
of `C`, equal or not, at distance `i`. Dividing by `#C` gives the usual `A_i`. -/
def distanceDistribution (C : Finset (ι → α)) (i : ℕ) : ℕ :=
  #{p ∈ C ×ˢ C | hammingDist p.1 p.2 = i}

end BoundsOnCodes

```
