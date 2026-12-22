/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Int.Basic
public import TauCeti.Analysis.Convex.Sequence.Face
public import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Mathlib.Tactic.Linarith

/-!
# Supporting faces of integer-indexed height sequences

For a two-sided height sequence `a : ℤ → WithTop ℝ`, the slopes at which the supporting value
`TauCeti.intSupportingValue a σ` is not `⊥` form a convex set, and on it the real supporting
value is concave. No convexity or admissibility of `a` is needed. Unlike the one-sided case this
set need not be a half-line: for `|n|` it is the interval `[-1, 1]`.

A supporting line of slope `σ` lies below every height, and its supporting face is the set of
indices where equality holds. For a convex sequence every supporting face is order connected,
so a finite nonempty one is an integer interval `[l, u]`. The predicate
`TauCeti.IsIntFiniteFace h σ l u` records these endpoints, which are unique. A supporting face
may also be infinite: for `|n|` the contact set at slope `1` is all of `ℕ`, and this is not a
finite face.

For a lower convex envelope `h` of `a`, every contact point of a supporting line at which the
contact set stops, on either side, is an original point. In particular the endpoints of each
finite face of `h` are the least and greatest contact points of `a` with its supporting line.
No first point is needed: the finite domain may be unbounded in both directions.

When `a n = ⊤` for `n < k`, the finite faces of `TauCeti.intLowerConvexEnvelope a` are those of
the one-sided envelope of the tail `n ↦ a (k + n)`, translated by `k`.

## Main definitions

* `TauCeti.IsIntSupportingLine`: an affine line lying below a two-sided sequence.
* `TauCeti.intSupportingFace`: the contact set of a line with a two-sided sequence.
* `TauCeti.IsIntFiniteFace`: a finite face with integer endpoints `l ≤ u`.

## Main results

* `TauCeti.concaveOn_intSupportingValue_toReal`: concavity of the real supporting value.
* `TauCeti.IsIntConvexSeq.ordConnected_intSupportingFace`: contact sets of convex sequences are
  order connected.
* `TauCeti.IsIntConvexSeq.exists_isIntFiniteFace_of_finite_intSupportingFace`: a finite nonempty
  contact set is a finite face.
* `TauCeti.IsIntFiniteFace.unique`: the endpoints of a finite face are unique.
* `TauCeti.IsIntLowerConvexEnvelope.eq_left_of_isIntFiniteFace` and
  `TauCeti.IsIntLowerConvexEnvelope.eq_right_of_isIntFiniteFace`: the endpoints of a finite
  envelope face are contact points of the original sequence.
* `TauCeti.isIntFiniteFace_intLowerConvexEnvelope_add_natCast_iff`: faces of an envelope whose
  finite domain is bounded below are faces of a one-sided envelope.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti

variable {a h : ℤ → WithTop ℝ} {σ c : ℝ}

/-! ### Concavity of supporting values -/

/-- A convex combination of two affine minorants of a height is an affine minorant of it. -/
private theorem coe_add_mul_le_of_convex_combination {x y c d u v t : ℝ} {z : WithTop ℝ}
    (hc : ((c + x * t : ℝ) : WithTop ℝ) ≤ z) (hd : ((d + y * t : ℝ) : WithTop ℝ) ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (((u * c + v * d) + (u • x + v • y) * t : ℝ) : WithTop ℝ) ≤ z := by
  induction z using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    rw [WithTop.coe_le_coe] at hc hd ⊢
    simp only [smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hc hu, mul_le_mul_of_nonneg_left hd hv,
      congrArg (· * r) huv]

/-- The slopes at which the supporting value of a two-sided sequence is not `⊥` form a convex
set. Unlike the one-sided case it need not be a half-line. -/
theorem convex_setOf_intSupportingValue_ne_bot (a : ℤ → WithTop ℝ) :
    Convex ℝ {σ | intSupportingValue a σ ≠ ⊥} := by
  intro x hx y hy u v hu hv huv
  obtain ⟨c, hc⟩ := intSupportingValue_ne_bot_iff.mp hx
  obtain ⟨d, hd⟩ := intSupportingValue_ne_bot_iff.mp hy
  exact intSupportingValue_ne_bot_iff.mpr ⟨u * c + v * d, fun n =>
    coe_add_mul_le_of_convex_combination (hc n) (hd n) hu hv huv⟩

/-- The real supporting value of a two-sided sequence is concave on the slopes where the
supporting value is not `⊥`. For the empty sequence it is the constant zero. No convexity or
admissibility is required. -/
theorem concaveOn_intSupportingValue_toReal (a : ℤ → WithTop ℝ) :
    ConcaveOn ℝ {σ | intSupportingValue a σ ≠ ⊥}
      (fun σ => (intSupportingValue a σ).toReal) := by
  obtain rfl | ha := eq_or_ne a ⊤
  · simpa using concaveOn_const (0 : ℝ) (convex_setOf_intSupportingValue_ne_bot ⊤)
  refine ⟨convex_setOf_intSupportingValue_ne_bot a, fun x hx y hy u v hu hv huv => ?_⟩
  have htop (σ : ℝ) : intSupportingValue a σ ≠ ⊤ :=
    fun hσ => ha (intSupportingValue_eq_top_iff.mp hσ)
  have hline (σ : ℝ) (hσ : intSupportingValue a σ ≠ ⊥) :=
    coe_le_intSupportingValue_iff.mp (EReal.coe_toReal_le hσ)
  have hxy : intSupportingValue a (u • x + v • y) ≠ ⊥ :=
    convex_setOf_intSupportingValue_ne_bot a hx hy hu hv huv
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal (htop _) hxy]
  refine coe_le_intSupportingValue_iff.mpr fun n => ?_
  simpa only [smul_eq_mul] using
    coe_add_mul_le_of_convex_combination (hline x hx n) (hline y hy n) hu hv huv

/-! ### Supporting lines and supporting faces -/

/-- A real affine line of slope `σ` and intercept `c` supports the two-sided sequence `h` from
below. -/
def IsIntSupportingLine (h : ℤ → WithTop ℝ) (σ c : ℝ) : Prop :=
  ∀ n : ℤ, ((c + σ * n : ℝ) : WithTop ℝ) ≤ h n

/-- A line supports a two-sided sequence exactly when it lies below every height. -/
theorem isIntSupportingLine_iff_forall :
    IsIntSupportingLine h σ c ↔ ∀ n : ℤ, ((c + σ * n : ℝ) : WithTop ℝ) ≤ h n :=
  Iff.rfl

/-- A line supports a two-sided sequence exactly when its intercept is at most the supporting
value. -/
theorem isIntSupportingLine_iff :
    IsIntSupportingLine h σ c ↔ (c : EReal) ≤ intSupportingValue h σ :=
  coe_le_intSupportingValue_iff.symm

/-- A two-sided sequence with a supporting line is admissible. -/
theorem IsIntSupportingLine.isIntAdmissible (hc : IsIntSupportingLine h σ c) :
    IsIntAdmissible h :=
  isIntAdmissible_iff.mpr ⟨c, σ, hc⟩

/-- A supporting line of a two-sided sequence, read on the one-sided tail from `k`, is a
supporting line of that tail with intercept moved to `k`. -/
theorem IsIntSupportingLine.isSupportingLine (hc : IsIntSupportingLine h σ c)
    (k : ℤ) : IsSupportingLine (fun n : ℕ => h (k + n)) σ (c + σ * k) :=
  isSupportingLine_iff_forall.mpr fun n => by
    simpa only [Int.cast_add, Int.cast_natCast, mul_add, add_assoc] using hc (k + n)

/-- The contact set of the line of slope `σ` and intercept `c` with a two-sided sequence. -/
def intSupportingFace (h : ℤ → WithTop ℝ) (σ c : ℝ) : Set ℤ :=
  {n | h n = ((c + σ * n : ℝ) : WithTop ℝ)}

/-- Membership in a supporting face means equality with its affine line. -/
@[simp] theorem mem_intSupportingFace {n : ℤ} :
    n ∈ intSupportingFace h σ c ↔ h n = ((c + σ * n : ℝ) : WithTop ℝ) :=
  Iff.rfl

/-- Contact at `k + n` is contact at `n` for the one-sided tail from `k`, with the intercept
moved to `k`. -/
theorem add_natCast_mem_intSupportingFace_iff {k : ℤ} {n : ℕ} :
    k + n ∈ intSupportingFace h σ c ↔
      n ∈ supportingFace (fun m : ℕ => h (k + m)) σ (c + σ * k) := by
  simp only [mem_intSupportingFace, mem_supportingFace, Int.cast_add, Int.cast_natCast, mul_add,
    add_assoc]

/-- A height on a supporting face is finite. -/
theorem ne_top_of_mem_intSupportingFace {n : ℤ} (hn : n ∈ intSupportingFace h σ c) :
    h n ≠ ⊤ := by
  rw [mem_intSupportingFace.mp hn]
  exact WithTop.coe_ne_top

/-- Contact with a supporting line identifies its intercept with the supporting value. -/
theorem intSupportingValue_eq_coe_of_mem_intSupportingFace (hc : IsIntSupportingLine h σ c)
    {n : ℤ} (hn : n ∈ intSupportingFace h σ c) : intSupportingValue h σ = (c : EReal) :=
  intSupportingValue_eq_of_forall_le_of_eq hc hn

/-- The contact indices of a supporting line on a convex two-sided sequence are order
connected. -/
theorem IsIntConvexSeq.ordConnected_intSupportingFace (hh : IsIntConvexSeq h)
    (hc : IsIntSupportingLine h σ c) : (intSupportingFace h σ c).OrdConnected := by
  refine ⟨fun i hi k hk j ⟨hij, hjk⟩ => ?_⟩
  -- Read the three indices in the one-sided tail starting at `i`.
  have key {m : ℤ} (hm : i ≤ m) : i + (((m - i).toNat : ℕ) : ℤ) = m := by omega
  have hface := (hh.isConvexSeq i).ordConnected_supportingFace (hc.isSupportingLine i)
  have hi' := add_natCast_mem_intSupportingFace_iff.mp ((key le_rfl).symm ▸ hi)
  have hk' := add_natCast_mem_intSupportingFace_iff.mp ((key (hij.trans hjk)).symm ▸ hk)
  have hj' : (j - i).toNat ∈ supportingFace (fun n : ℕ => h (i + n)) σ (c + σ * i) :=
    hface.out hi' hk' ⟨by omega, by omega⟩
  rwa [← add_natCast_mem_intSupportingFace_iff, key hij] at hj'

/-! ### Finite faces -/

/-- A finite face of slope `σ` of a two-sided sequence has integer endpoints `l ≤ u`, and the
contact set of its supporting line is exactly the integer interval `[l, u]`. -/
def IsIntFiniteFace (h : ℤ → WithTop ℝ) (σ : ℝ) (l u : ℤ) : Prop :=
  l ≤ u ∧ ∃ c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u

/-- A finite face is given by ordered endpoints together with a supporting intercept whose
contact set is exactly the endpoint interval. -/
theorem isIntFiniteFace_iff {l u : ℤ} :
    IsIntFiniteFace h σ l u ↔
      l ≤ u ∧ ∃ c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u :=
  Iff.rfl

namespace IsIntFiniteFace

variable {l u : ℤ}

/-- The left endpoint of a finite face is at most its right endpoint. -/
theorem left_le_right (hf : IsIntFiniteFace h σ l u) : l ≤ u :=
  hf.1

/-- A finite face admits a supporting intercept whose full contact set is its endpoint
interval. -/
theorem exists_intercept (hf : IsIntFiniteFace h σ l u) :
    ∃ c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u :=
  hf.2

/-- The height at the left endpoint of a finite face is finite. -/
theorem left_ne_top (hf : IsIntFiniteFace h σ l u) : h l ≠ ⊤ := by
  obtain ⟨c, -, hface⟩ := hf.exists_intercept
  exact ne_top_of_mem_intSupportingFace (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)

/-- The height at the right endpoint of a finite face is finite. -/
theorem right_ne_top (hf : IsIntFiniteFace h σ l u) : h u ≠ ⊤ := by
  obtain ⟨c, -, hface⟩ := hf.exists_intercept
  exact ne_top_of_mem_intSupportingFace (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)

/-- The supporting value at the slope of a finite face is the intercept of the face. -/
theorem intSupportingValue_eq (hf : IsIntFiniteFace h σ l u) {c : ℝ}
    (hc : IsIntSupportingLine h σ c) (hface : intSupportingFace h σ c = Set.Icc l u) :
    intSupportingValue h σ = (c : EReal) :=
  intSupportingValue_eq_coe_of_mem_intSupportingFace hc
    (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)

/-- The intercept cutting out a finite face is unique. -/
theorem existsUnique_intercept (hf : IsIntFiniteFace h σ l u) :
    ∃! c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  exact ⟨c, ⟨hc, hface⟩, fun d hd => EReal.coe_injective
    ((hf.intSupportingValue_eq hd.1 hd.2).symm.trans (hf.intSupportingValue_eq hc hface))⟩

/-- A finite face has unique endpoints. -/
theorem unique (hf : IsIntFiniteFace h σ l u) {l' u' : ℤ} (hf' : IsIntFiniteFace h σ l' u') :
    l = l' ∧ u = u' := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  obtain ⟨d, hd, hface'⟩ := hf'.exists_intercept
  obtain rfl : c = d := EReal.coe_injective
    ((hf.intSupportingValue_eq hc hface).symm.trans (hf'.intSupportingValue_eq hd hface'))
  exact (Set.Icc_eq_Icc_iff hf.left_le_right).mp (hface.symm.trans hface')

/-- If all heights before `k` are infinite, a finite face starts at or after `k`. -/
theorem le_left {k : ℤ} (hk : ∀ n < k, h n = ⊤) (hf : IsIntFiniteFace h σ l u) : k ≤ l :=
  not_lt.mp fun hlk => hf.left_ne_top (hk l hlk)

end IsIntFiniteFace

/-- A finite nonempty contact set of a supporting line with a convex two-sided sequence is a
finite face, whose endpoints are its least and greatest elements. -/
theorem IsIntConvexSeq.exists_isIntFiniteFace_of_finite_intSupportingFace
    (hh : IsIntConvexSeq h) (hc : IsIntSupportingLine h σ c)
    (hfinite : (intSupportingFace h σ c).Finite) (hne : (intSupportingFace h σ c).Nonempty) :
    ∃ l u : ℤ, IsIntFiniteFace h σ l u := by
  let s := intSupportingFace h σ c
  have hseq : s = Set.Icc (sInf s) (sSup s) :=
    (hne.ordConnected_iff_of_bdd hfinite.bddBelow hfinite.bddAbove).mp
      (hh.ordConnected_intSupportingFace hc)
  exact ⟨sInf s, sSup s, csInf_le_csSup hne hfinite.bddBelow hfinite.bddAbove, c, hc, hseq⟩

/-! ### Faces of lower convex envelopes -/

namespace IsIntLowerConvexEnvelope

/-- A two-sided sequence and its lower convex envelope have the same supporting lines. -/
theorem isIntSupportingLine_iff (hh : IsIntLowerConvexEnvelope a h) :
    IsIntSupportingLine h σ c ↔ IsIntSupportingLine a σ c := by
  rw [TauCeti.isIntSupportingLine_iff, TauCeti.isIntSupportingLine_iff, hh.intSupportingValue_eq]

/-- Every contact point of a supporting line with the original heights is a contact point with
their lower convex envelope. -/
theorem intSupportingFace_subset (hh : IsIntLowerConvexEnvelope a h)
    (hc : IsIntSupportingLine a σ c) : intSupportingFace a σ c ⊆ intSupportingFace h σ c :=
  fun n hn => le_antisymm ((hh.le n).trans_eq hn) (hh.greatest (isIntConvexSeq_affine c σ) hc n)

/-- At an index where a lower convex envelope lies strictly below the original height, the
envelope is the midpoint of its two neighbours, which are therefore finite. The finite domain
may be unbounded in both directions. -/
theorem add_self_eq_add_of_lt (hh : IsIntLowerConvexEnvelope a h) {n : ℤ} (hlt : h n < a n) :
    h n + h n = h (n - 1) + h (n + 1) := by
  have hn_top : h n ≠ ⊤ := ne_top_of_lt hlt
  have hlt' : (((h n).untop₀ : ℝ) : WithTop ℝ) < a n := by
    rwa [WithTop.coe_untop₀_of_ne_top hn_top]
  by_contra hne
  -- A height strictly between the envelope and the original point keeps the envelope convex.
  obtain ⟨y, hy₀, hya, hyavg⟩ : ∃ y : ℝ, (h n).untop₀ < y ∧ (y : WithTop ℝ) ≤ a n ∧
      (h (n - 1) ≠ ⊤ → h (n + 1) ≠ ⊤ →
        2 * y ≤ (h (n - 1)).untop₀ + (h (n + 1)).untop₀) := by
    by_cases hnb : h (n - 1) ≠ ⊤ ∧ h (n + 1) ≠ ⊤
    · have e₁ : n - 1 + 1 = n := by omega
      have e₂ : n - 1 + 2 = n + 1 := by omega
      have hconv := hh.isIntConvexSeq.two_mul_le (n - 1) hnb.1 (e₂ ▸ hnb.2)
      rw [e₁, e₂] at hconv
      have hstrict : 2 * (h n).untop₀ < (h (n - 1)).untop₀ + (h (n + 1)).untop₀ :=
        hconv.lt_of_ne fun heq => hne (by
          rw [← WithTop.coe_untop₀_of_ne_top hn_top, ← WithTop.coe_untop₀_of_ne_top hnb.1,
            ← WithTop.coe_untop₀_of_ne_top hnb.2, ← WithTop.coe_add, ← WithTop.coe_add,
            WithTop.coe_eq_coe]
          linarith)
      obtain ⟨z, hz₀, hz⟩ := exists_between (lt_min hlt' (WithTop.coe_lt_coe.mpr
        (show (h n).untop₀ < ((h (n - 1)).untop₀ + (h (n + 1)).untop₀) / 2 by linarith)))
      lift z to ℝ using ne_top_of_lt hz
      have hzavg := WithTop.coe_le_coe.mp (hz.le.trans (min_le_right _ _))
      exact ⟨z, WithTop.coe_lt_coe.mp hz₀, hz.le.trans (min_le_left _ _),
        fun _ _ => by linarith⟩
    · obtain ⟨z, hz₀, hz⟩ := exists_between hlt'
      lift z to ℝ using ne_top_of_lt hz
      exact ⟨z, WithTop.coe_lt_coe.mp hz₀, hz.le, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hnb⟩
  have hmax := hh.greatest (hh.isIntConvexSeq.update_of_le hn_top hy₀.le hyavg)
    (update_le_iff.mpr ⟨hya, fun k _ => hh.le k⟩) n
  rw [Function.update_self, ← WithTop.coe_untop₀_of_ne_top hn_top, WithTop.coe_le_coe] at hmax
  linarith

/-- A contact point of a supporting line with a lower convex envelope at which the contact set
stops, on the left or on the right, is an original point. The finite domain may be unbounded
in both directions. -/
theorem eq_of_mem_intSupportingFace (hh : IsIntLowerConvexEnvelope a h)
    (hc : IsIntSupportingLine h σ c) {n : ℤ} (hn : n ∈ intSupportingFace h σ c)
    (hout : n - 1 ∉ intSupportingFace h σ c ∨ n + 1 ∉ intSupportingFace h σ c) :
    h n = a n := by
  by_contra hne
  have heq := hh.add_self_eq_add_of_lt ((hh.le n).lt_of_ne hne)
  rw [mem_intSupportingFace.mp hn] at heq
  obtain ⟨hl_top, hr_top⟩ := WithTop.add_ne_top.mp (heq ▸ WithTop.add_ne_top.mpr
    ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩)
  have hl := hc (n - 1)
  have hr := hc (n + 1)
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hl_top
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hr_top
  simp only [mem_intSupportingFace, ← hp, ← hq, WithTop.coe_eq_coe, WithTop.coe_le_coe,
    ← WithTop.coe_add] at heq hl hr hout
  push_cast at hl hr hout
  rcases hout with hout | hout
  · linarith [hl.lt_of_ne (Ne.symm hout)]
  · linarith [hr.lt_of_ne (Ne.symm hout)]

/-- The left endpoint of a finite face of a lower convex envelope is an original point. -/
theorem eq_left_of_isIntFiniteFace (hh : IsIntLowerConvexEnvelope a h) {l u : ℤ}
    (hf : IsIntFiniteFace h σ l u) : h l = a l := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  refine hh.eq_of_mem_intSupportingFace hc (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
    (.inl fun hl => ?_)
  have := (hface.subset hl).1
  omega

/-- The right endpoint of a finite face of a lower convex envelope is an original point. -/
theorem eq_right_of_isIntFiniteFace (hh : IsIntLowerConvexEnvelope a h) {l u : ℤ}
    (hf : IsIntFiniteFace h σ l u) : h u = a u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  refine hh.eq_of_mem_intSupportingFace hc (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)
    (.inr fun hu => ?_)
  have := (hface.subset hu).2
  omega

/-- The endpoints of a finite face of a lower convex envelope are the least and greatest
original points touching its supporting line. Interior original points need not lie on it. -/
theorem exists_isIntSupportingLine_isLeast_isGreatest_of_isIntFiniteFace
    (hh : IsIntLowerConvexEnvelope a h) {l u : ℤ} (hf : IsIntFiniteFace h σ l u) :
    ∃ c : ℝ, IsIntSupportingLine a σ c ∧
      IsLeast (intSupportingFace a σ c) l ∧ IsGreatest (intSupportingFace a σ c) u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hac : IsIntSupportingLine a σ c := hh.isIntSupportingLine_iff.mp hc
  have hsub : intSupportingFace a σ c ⊆ Set.Icc l u :=
    (hh.intSupportingFace_subset hac).trans hface.subset
  refine ⟨c, hac, ⟨?_, fun n hn => (hsub hn).1⟩, ⟨?_, fun n hn => (hsub hn).2⟩⟩
  · rw [mem_intSupportingFace, ← hh.eq_left_of_isIntFiniteFace hf]
    exact hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
  · rw [mem_intSupportingFace, ← hh.eq_right_of_isIntFiniteFace hf]
    exact hface.symm.subset ⟨hf.left_le_right, le_rfl⟩

end IsIntLowerConvexEnvelope

/-! ### Sequences with a first finite index -/

/-- If all heights of a two-sided sequence before `k` are infinite, its finite faces with
endpoints `k + l` and `k + u` are the finite faces of its one-sided tail from `k` with endpoints
`l` and `u`. By `TauCeti.IsIntFiniteFace.le_left` it has no other finite faces. -/
theorem isIntFiniteFace_add_natCast_iff {k : ℤ} (hk : ∀ n < k, h n = ⊤) {l u : ℕ} :
    IsIntFiniteFace h σ (k + l) (k + u) ↔ IsFiniteFace (fun n : ℕ => h (k + n)) σ l u := by
  constructor
  · rintro ⟨hlu, c, hc, hface⟩
    refine isFiniteFace_iff.mpr
      ⟨by omega, c + σ * k, hc.isSupportingLine k, Set.ext fun n => ?_⟩
    rw [← add_natCast_mem_intSupportingFace_iff, hface]
    simp only [Set.mem_Icc]
    omega
  · intro hf
    obtain ⟨hlu, c, hc, hface⟩ := isFiniteFace_iff.mp hf
    have hc' : IsIntSupportingLine h σ (c - σ * k) := fun n => by
      rcases lt_or_ge n k with hn | hn
      · rw [hk n hn]
        exact le_top
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = k + i := ⟨(n - k).toNat, by omega⟩
        convert isSupportingLine_iff_forall.mp hc i using 2
        push_cast
        ring
    refine ⟨by omega, c - σ * k, hc', Set.ext fun n => ?_⟩
    rcases lt_or_ge n k with hn | hn
    · simp only [Set.mem_Icc]
      exact iff_of_false (fun hmem => ne_top_of_mem_intSupportingFace hmem (hk n hn))
        (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = k + i := ⟨(n - k).toNat, by omega⟩
      rw [add_natCast_mem_intSupportingFace_iff, sub_add_cancel, hface]
      simp only [Set.mem_Icc]
      omega

/-- If `a n = ⊤` for `n < k`, the finite faces of the two-sided lower convex envelope of `a` are
those of the one-sided envelope of `n ↦ a (k + n)`, translated by `k`. Every finite face of the
two-sided envelope has this form, by `TauCeti.IsIntFiniteFace.le_left`. -/
theorem isIntFiniteFace_intLowerConvexEnvelope_add_natCast_iff {k : ℤ}
    (hk : ∀ n < k, a n = ⊤) {l u : ℕ} :
    IsIntFiniteFace (intLowerConvexEnvelope a) σ (k + l) (k + u) ↔
      IsFiniteFace (lowerConvexEnvelope fun n : ℕ => a (k + n)) σ l u := by
  have hk' : ∀ n < k, intLowerConvexEnvelope a n = ⊤ := fun n hn => by
    rw [intLowerConvexEnvelope_eq_of_forall_lt hk,
      Function.extend_natCast_of_neg _ _ (by omega), Pi.top_apply]
  have htail : (fun n : ℕ => intLowerConvexEnvelope a (k + n)) =
      lowerConvexEnvelope fun n : ℕ => a (k + n) := funext fun n => by
    rw [intLowerConvexEnvelope_eq_of_forall_lt hk, add_sub_cancel_left,
      Nat.cast_injective.extend_apply]
  rw [isIntFiniteFace_add_natCast_iff hk', htail]

/-! ### Examples -/

/-- The contact set of `|n|` with the line of slope `1` through the origin is all of `ℕ`. -/
example : intSupportingFace (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) 1 0 = Set.Ici 0 := by
  ext n
  simp only [mem_intSupportingFace, WithTop.coe_eq_coe, zero_add, one_mul, abs_eq_self,
    Set.mem_Ici, Int.cast_nonneg_iff]

/-- The heights `|n|` have the single point `0` as their finite face of slope `0`. -/
example : IsIntFiniteFace (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) 0 0 0 := by
  refine ⟨le_rfl, 0, fun n => ?_, Set.ext fun n => ?_⟩
  · simp only [zero_mul, add_zero, WithTop.coe_le_coe]
    exact abs_nonneg _
  · simp only [mem_intSupportingFace, WithTop.coe_eq_coe, zero_mul, add_zero, abs_eq_zero,
      Int.cast_eq_zero, Set.Icc_self, Set.mem_singleton_iff]

/-- The heights `|n|` have no finite face of slope `1`: its contact set is infinite. -/
example (l u : ℤ) : ¬IsIntFiniteFace (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) 1 l u := by
  rintro ⟨hlu, c, hc, hface⟩
  have hl : l ∈ intSupportingFace (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) 1 c :=
    hface.symm.subset ⟨le_rfl, hlu⟩
  have h0 := hc 0
  simp only [mem_intSupportingFace, WithTop.coe_eq_coe, one_mul] at hl
  simp only [Int.cast_zero, mul_zero, add_zero, abs_zero, WithTop.coe_le_coe] at h0
  -- The face starts at a nonnegative index, where the line of slope `1` has intercept `0`.
  have hl0 : (0 : ℝ) ≤ l := by
    by_contra hneg
    rw [abs_of_neg (not_le.mp hneg)] at hl
    linarith
  rw [abs_of_nonneg hl0] at hl
  have hu : u + 1 ∈ intSupportingFace (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) 1 c := by
    have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
    have hu0 : (0 : ℝ) ≤ ((u + 1 : ℤ) : ℝ) := by push_cast; linarith
    simp only [mem_intSupportingFace, WithTop.coe_eq_coe, one_mul]
    rw [abs_of_nonneg hu0]
    linarith
  have := (hface.subset hu).2
  omega

end TauCeti
