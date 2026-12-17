# Roadmap README, PaleyGraphsAndCharacterSums section 3.3

### 3.3 Edge distribution

Prove `abs_card_interedges_paleyGraph_sub_le`: if `q ≡ 1 (mod 4)`, then for all sets `S`, `T` of
vertices, `|e(S, T) − |S||T|/2| ≤ (√q + 2) √(|S||T|)/2`. Since `√(|S||T|) ≤ q`, the discrepancy is
at most `(√q + 2) q/2`, a fraction `(√q + 2)/(2q)` of `q²`, which tends to `0`: the Paley graphs
have edge density `1/2` with vanishing discrepancy (Zhao, Example 3.1.10, p. 94, for prime `q`,
via Theorem 3.3.12; Bonato, §3, p. 6, mentions it). The constant is the route's.

Route: the graph is `d`-regular with `d = (q − 1)/2` (1.2), and by 2.2 every eigenvalue of index
`i ≥ 1` has absolute value at most `β = (√q + 1)/2`. The expander mixing lemma
`abs_card_interedges_sub_le` of SpectralGraphBounds gives, with `s = |S|`, `t = |T|`,
`|e(S, T) − (q − 1)st/(2q)| ≤ β √(st(1 − s/q)(1 − t/q)) ≤ β √(st)`. Then
`|e(S, T) − st/2| ≤ β √(st) + st/(2q)`, and `st/(2q) ≤ √(st)/2` because `√(st) ≤ q`.

**Checks.**
- `S = T = F`: every vertex has `(q − 1)/2` neighbours, so `e(F, F) = q(q − 1)/2` and the left
  side is `|q(q − 1)/2 − q²/2| = q/2`, against `(√q + 2) q/2` on the right.
- `q = 9`, `S = T = 𝔽₃` (the clique of 3.2): `e = 6`, `|6 − 9/2| = 3/2 ≤ (3 + 2) · 3/2`.
- Verified by exhaustive search over all pairs `(S, T)` for `q = 5, 9`, and over `S = T` for
  `q = 13`.
- `q ≡ 1 (mod 4)` is needed: over `𝔽₇` the graph is `K₇`; for `S = T = F`, `e = 42` and
  `|42 − 49/2| = 17.5 > (√7 + 2) · 7/2 ≈ 16.26`.

*Needs:* 1.2, 2.2; SpectralGraphBounds 4.1 (`abs_card_interedges_sub_le`); Mathlib
`SimpleGraph.interedges`.


# Suggested.lean (header, lines 1-45)

```lean
import Mathlib

/-!
# Paley graphs and character sums: target signatures

**This file is not the roadmap.** The roadmap is `README.md`. This file states the roadmap's
headline theorems against the pinned Mathlib and Tau Ceti, each with `sorry`, together with the
few definitions they need; every definition has a real body. Every headline theorem of the README
is statable at the pins and is stated here. The README's remaining API lists and Checks are not
restated.

The carrier is a finite field `F` (`[Field F] [Finite F] [DecidableEq F]`, `q = Nat.card F`),
read as a `Fintype` through `Fintype.ofFinite`, a local instance; the index type of the sorted
eigenvalues is therefore `Fin (Fintype.card F)`, and `Fintype.card F = Nat.card F`.
The Paley graph is `SimpleGraph.fromRel` of the relation "`x - y` is a square", so that two
distinct elements are adjacent when `x - y` or `y - x` is a square. When `q % 4 = 1`, `-1` is a
square and this is the usual Paley graph; for every other finite field it is the complete graph.
The quadratic character is Mathlib's `quadraticChar F`, valued in `ℤ`, with value `0` at `0`. The
canonical additive character `stdAddChar F`, `x ↦ e(Tr_{F/𝔽_p}(x)/p)`, is copied verbatim from
CharacterSumsOverFiniteFields 0.1, and the sorted adjacency eigenvalues `adjEigenvalues` are
copied verbatim from SpectralGraphBounds 1.1; no roadmap module is imported. The Paley tournament
is a Mathlib `Digraph`, with an arc from `x` to `y` when `y - x` is a nonzero square.
-/

noncomputable section

open SimpleGraph Finset

namespace TauCetiRoadmap.PaleyGraphsAndCharacterSums

universe u

/-! ## Layer 1: the Paley graph -/

/-- **1.1** The Paley graph of a field `F`: distinct `x` and `y` are adjacent when `x - y` or
`y - x` is a square. For a finite field with `q % 4 = 1` this is "`x - y` is a nonzero square". -/
def paleyGraph (F : Type*) [Field F] : SimpleGraph F :=
  SimpleGraph.fromRel fun x y => IsSquare (x - y)

/-- **1.1** Adjacency in the Paley graph of a finite field is decidable. -/
instance instDecidableRelPaleyGraphAdj (F : Type*) [Field F] [Finite F] [DecidableEq F] :
    DecidableRel (paleyGraph F).Adj :=
  haveI := Fintype.ofFinite F
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (IsSquare (x - y) ∨ IsSquare (y - x))))

```

# Suggested.lean (lines 125-150)

```lean
/-! ## Layer 3: cliques, independent sets and edge distribution -/

omit [DecidableEq F] in
/-- **3.1** For `q % 4 = 1` the independence number and the clique number of the Paley graph are
at most `√q`. -/
theorem indepNum_le_sqrt_and_cliqueNum_le_sqrt (hF : Nat.card F % 4 = 1) :
    ((paleyGraph F).indepNum : ℝ) ≤ Real.sqrt (Nat.card F) ∧
      ((paleyGraph F).cliqueNum : ℝ) ≤ Real.sqrt (Nat.card F) := by
  sorry

omit [DecidableEq F] in
/-- **3.2** If `q % 4 = 1` and `q = m²`, the independence number and the clique number of the
Paley graph are both `m`: the subfield with `m` elements is a clique. -/
theorem indepNum_eq_and_cliqueNum_eq_of_sq (hF : Nat.card F % 4 = 1) {m : ℕ}
    (hm : m ^ 2 = Nat.card F) :
    (paleyGraph F).indepNum = m ∧ (paleyGraph F).cliqueNum = m := by
  sorry

/-- **3.3** Edge distribution in the Paley graph, for `q % 4 = 1`: for all sets `S`, `T` of
vertices, the number `e(S, T)` of ordered adjacent pairs in `S × T` differs from `|S| |T| / 2` by
at most `(√q + 2) √(|S| |T|) / 2`. -/
theorem abs_card_interedges_paleyGraph_sub_le (hF : Nat.card F % 4 = 1) (S T : Finset F) :
    |(#((paleyGraph F).interedges S T) : ℝ) - #S * #T / 2| ≤
      (Real.sqrt (Nat.card F) + 2) * Real.sqrt (#S * #T) / 2 := by
  sorry

```
