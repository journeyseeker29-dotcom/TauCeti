/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PiLex
public import TauCeti.MeasureTheory.Covering.DyadicCubes.ClosedCubes
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.Order

/-!
# Tree order and exact nested partition in a net tree

For a net tree `T`, `treeLT T k` is a strict total order on the level-`k` net that is
compatible with the parent map, and `cube T k z` is the part of the preliminary closed cube
`closedCube T k z` not covered by the cubes of the smaller centres.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.treeLT_of_parent`: if `T.parent k w₁` precedes
  `T.parent k w₂`, then `w₁` precedes `w₂`.
* `TauCeti.DyadicSystem.Construction.NetTree.iUnion_cube`: the cubes `cube T k z`, for
  `z ∈ centers T k`, cover `X`.
* `TauCeti.DyadicSystem.Construction.NetTree.cube_subset_ancestor`: `cube T (k + n) w` is contained
  in `cube T k (ancestor T k n w)` for `w ∈ centers T (k + n)`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33.
-/

public section

open Metric Set

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X]

/-- Two nodes `(k₁, x₁)` and `(k₂, x₂)` of the ancestor forest of `T` lie in the same tree if
they have a common ancestor at some level `m ≤ min k₁ k₂`. -/
def SameTree (T : NetTree X) (p q : ℤ × X) : Prop :=
  ∃ m : ℤ, m ≤ p.1 ∧ m ≤ q.1 ∧ ancestor T m (p.1 - m).toNat p.2 = ancestor T m (q.1 - m).toNat q.2

theorem ancestor_lower (T : NetTree X) {m₁ m₂ k : ℤ} (h12 : m₁ ≤ m₂) (h2k : m₂ ≤ k) (x : X) :
    ancestor T m₁ (k - m₁).toNat x =
      ancestor T m₁ (m₂ - m₁).toNat (ancestor T m₂ (k - m₂).toNat x) := by
  rw [show (k - m₁).toNat = (m₂ - m₁).toNat + (k - m₂).toNat by omega, ancestor_add,
    show m₁ + ((m₂ - m₁).toNat : ℤ) = m₂ by omega]

theorem sameTree_equivalence (T : NetTree X) : Equivalence T.SameTree where
  refl p := ⟨p.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨m, h1, h2, h⟩ ↦ ⟨m, h2, h1, h.symm⟩
  trans := by
    rintro p q r ⟨m₁, h1p, h1q, heq1⟩ ⟨m₂, h2q, h2r, heq2⟩
    refine ⟨min m₁ m₂, (min_le_left _ _).trans h1p, (min_le_right _ _).trans h2r, ?_⟩
    rw [ancestor_lower T (min_le_left _ _) h1p, heq1, ← ancestor_lower T (min_le_left _ _) h1q,
      ancestor_lower T (min_le_right _ _) h2q, heq2, ← ancestor_lower T (min_le_right _ _) h2r]

/-- The equivalence relation `SameTree T`, packaged as a `Setoid`. -/
def sameTreeSetoid (T : NetTree X) : Setoid (ℤ × X) := ⟨T.SameTree, T.sameTree_equivalence⟩

theorem sameTree_parent (T : NetTree X) (k : ℤ) (w : X) :
    T.SameTree (k + 1, w) (k, parentPt T k w) :=
  ⟨k, by omega, le_rfl, by simp [ancestor_one]⟩

/-- The significance order on the coordinates `none, some n`: `none` (the tree) comes first,
then `some n` in decreasing order of `n`. -/
def coordLT : Option ℕ → Option ℕ → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some m, some n => n < m

theorem coordLT_trichotomy (i j : Option ℕ) : coordLT i j ∨ i = j ∨ coordLT j i := by
  rcases i with _ | m <;> rcases j with _ | n
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl trivial
  · exact Or.inr (Or.inr trivial)
  · rcases lt_trichotomy n m with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- The key of the node `(k, z)`: its tree at `none`, and its ancestor `ancestor T (k - n) n z`
at `some n`. -/
noncomputable def treeKey (T : NetTree X) (k : ℤ) (z : X) :
    Option ℕ → Quotient T.sameTreeSetoid ⊕ X
  | none => .inl (Quotient.mk T.sameTreeSetoid (k, z))
  | some n => .inr (ancestor T (k - n) n z)

/-- Tree-compatible strict total order on the level-`k` net: the lexicographic order on keys,
comparing first the trees and then the ancestors from the top down, each by
`WellOrderingRel`. -/
noncomputable def treeLT (T : NetTree X) (k : ℤ) (z₁ z₂ : X) : Prop :=
  Pi.Lex coordLT (fun _ ↦ WellOrderingRel) (T.treeKey k z₁) (T.treeKey k z₂)

theorem treeKey_parent_none (T : NetTree X) (k : ℤ) (w : X) :
    T.treeKey (k + 1) w none = T.treeKey k (parentPt T k w) none :=
  congrArg Sum.inl (Quotient.sound ⟨k, by omega, le_rfl, by simp [ancestor_one]⟩)

theorem treeKey_parent_succ (T : NetTree X) (k : ℤ) (n : ℕ) (w : X) :
    T.treeKey (k + 1) w (some (n + 1)) = T.treeKey k (parentPt T k w) (some n) := by
  show Sum.inr (ancestor T (k + 1 - ((n + 1 : ℕ) : ℤ)) (n + 1) w) =
    .inr (ancestor T (k - n) n (parentPt T k w))
  rw [show k + 1 - ((n + 1 : ℕ) : ℤ) = k - (n : ℤ) by omega,
    ancestor_add, ancestor_one, show k - (n : ℤ) + (n : ℤ) = k by omega]


theorem treeLT_irrefl (T : NetTree X) (k : ℤ) (z : X) : ¬T.treeLT k z z :=
  fun ⟨_, _, h⟩ ↦ irrefl_of WellOrderingRel _ h

theorem treeLT_trans (T : NetTree X) (k : ℤ) {z₁ z₂ z₃ : X} (h12 : T.treeLT k z₁ z₂)
    (h23 : T.treeLT k z₂ z₃) : T.treeLT k z₁ z₃ := by
  obtain ⟨i, hi, hlt⟩ := h12
  obtain ⟨j, hj, hlt'⟩ := h23
  rcases coordLT_trichotomy i j with h | rfl | h
  · exact ⟨i, fun l hl ↦ (hi l hl).trans (hj l (hl.trans h)), (hj i h).symm ▸ hlt⟩
  · exact ⟨i, fun l hl ↦ (hi l hl).trans (hj l hl), trans_of WellOrderingRel hlt hlt'⟩
  · exact ⟨j, fun l hl ↦ (hi l (hl.trans h)).trans (hj l hl), (hi j h).symm ▸ hlt'⟩

theorem ancestor_eq_of_le (T : NetTree X) (k : ℤ) {z₁ z₂ : X} {n m : ℕ} (hnm : n ≤ m)
    (heq : ancestor T (k - n) n z₁ = ancestor T (k - n) n z₂) :
    ancestor T (k - m) m z₁ = ancestor T (k - m) m z₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + n := ⟨m - n, by omega⟩
  rw [ancestor_add, ancestor_add, show k - ((d + n : ℕ) : ℤ) + (d : ℤ) = k - (n : ℤ) by omega]
  exact congrArg _ heq

theorem treeLT_total (T : NetTree X) (k : ℤ) {z₁ z₂ : X} (hne : z₁ ≠ z₂) :
    T.treeLT k z₁ z₂ ∨ T.treeLT k z₂ z₁ := by
  classical
  have lex : ∀ i, (∀ j, coordLT j i → T.treeKey k z₁ j = T.treeKey k z₂ j) →
      T.treeKey k z₁ i ≠ T.treeKey k z₂ i → T.treeLT k z₁ z₂ ∨ T.treeLT k z₂ z₁ := by
    intro i hi hne'
    rcases trichotomous_of WellOrderingRel (T.treeKey k z₁ i) (T.treeKey k z₂ i) with h | h | h
    · exact Or.inl ⟨i, hi, h⟩
    · exact absurd h hne'
    · exact Or.inr ⟨i, fun j hj ↦ (hi j hj).symm, h⟩
  by_cases hq : T.treeKey k z₁ none = T.treeKey k z₂ none
  swap
  · exact lex none (fun j hj ↦ absurd hj (by rcases j <;> simp [coordLT])) hq
  -- same tree: the centres merge `Nat.find hex` levels above `k`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ancestor T (k - N) N z₁ = ancestor T (k - N) N z₂ := by
    obtain ⟨m, hm, -, heq⟩ := Quotient.exact (Sum.inl.inj hq)
    exact ⟨(k - m).toNat, by rwa [show k - ((k - m).toNat : ℤ) = m by omega]⟩
  have hex : ∃ d : ℕ, ancestor T (k - d) d z₁ = ancestor T (k - d) d z₂ := ⟨N, hN⟩
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
    hne (by simpa using h0 ▸ Nat.find_spec hex)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine lex (some n) ?_ ?_
  · rintro (_ | m) hj
    · exact hq
    · exact congrArg Sum.inr
        (ancestor_eq_of_le T k (by have : n < m := hj; omega) (Nat.find_spec hex))
  · intro heq
    exact Nat.find_min hex (m := n) (by omega) (Sum.inr.inj heq)

/-- **Tree compatibility:** if `T.parent k w₁` precedes `T.parent k w₂`, then `w₁` precedes
`w₂`. -/
theorem treeLT_of_parent (T : NetTree X) {k : ℤ} {w₁ w₂ : X}
    (h : T.treeLT k (parentPt T k w₁) (parentPt T k w₂)) : T.treeLT (k + 1) w₁ w₂ := by
  obtain ⟨i, hi, hlt⟩ := h
  have hnone : coordLT none i → False := by rcases i with _ | n <;> simp [coordLT]
  rcases i with _ | n
  · refine ⟨none, fun j hj ↦ absurd hj (hnone hj), ?_⟩
    rw [treeKey_parent_none, treeKey_parent_none]; exact hlt
  · refine ⟨some (n + 1), fun j hj ↦ ?_, ?_⟩
    · rcases j with _ | (_ | m)
      · exact treeKey_parent_none T k w₁ |>.trans ((hi none trivial).trans
          (treeKey_parent_none T k w₂).symm)
      · exact absurd hj (by simp [coordLT])
      · have hm : coordLT (some m) (some n) := Nat.succ_lt_succ_iff.1 hj
        exact (treeKey_parent_succ T k m w₁).trans ((hi (some m) hm).trans
          (treeKey_parent_succ T k m w₂).symm)
    · rw [treeKey_parent_succ, treeKey_parent_succ]; exact hlt

/-- Exact dyadic cube: `cube T k z = closedCube T k z \ ⋃_{z' < z} closedCube T k z'`. -/
noncomputable def cube (T : NetTree X) (k : ℤ) (z : X) : Set X :=
  closedCube T k z \ ⋃ z' ∈ {z' ∈ centers T k | T.treeLT k z' z}, closedCube T k z'

theorem mem_cube_iff (T : NetTree X) (k : ℤ) (z x : X) :
    x ∈ T.cube k z ↔
      x ∈ closedCube T k z ∧ ∀ z' ∈ centers T k, T.treeLT k z' z → x ∉ closedCube T k z' := by
  simp only [cube, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
  tauto

theorem measurableSet_cube (T : NetTree X) [MeasurableSpace X] [BorelSpace X] (k : ℤ) (z : X) :
    MeasurableSet (T.cube k z) :=
  isClosed_closure.measurableSet.diff
    (MeasurableSet.biUnion ((countable_centers T k).mono fun _ h ↦ h.1)
      fun _ _ ↦ isClosed_closure.measurableSet)

theorem pairwiseDisjoint_cube (T : NetTree X) (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun z : centers T k ↦ T.cube k z.val) := fun z₁ z₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  rcases T.treeLT_total k (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
  · exact hx₂.2 (mem_biUnion ⟨z₁.property, hlt⟩ hx₁.1)
  · exact hx₁.2 (mem_biUnion ⟨z₂.property, hgt⟩ hx₂.1)

/-- `treeLT T k` is a strict order, so a finite nonempty set has a minimal element. -/
instance (T : NetTree X) (k : ℤ) : IsStrictOrder X (T.treeLT k) where
  irrefl := T.treeLT_irrefl k
  trans _ _ _ := T.treeLT_trans k

theorem exists_min_treeLT (T : NetTree X) (k : ℤ) {S : Set X} (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ z ∈ S, ∀ z' ∈ S, ¬T.treeLT k z' z := by
  obtain ⟨⟨z, hz⟩, -, hmin⟩ :=
    (hfin.wellFoundedOn (r := T.treeLT k)).has_min univ ⟨⟨_, hne.some_mem⟩, trivial⟩
  exact ⟨z, hz, fun z' hz' ↦ hmin ⟨z', hz'⟩ trivial⟩

theorem iUnion_cube (T : NetTree X) (k : ℤ) : (⋃ z : centers T k, T.cube k z.val) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨z, ⟨hzZ, hxq⟩, hzmin⟩ :=
    T.exists_min_treeLT k (finite_mem_closedCube T k x) (exists_mem_closedCube T k x)
  refine mem_iUnion.2 ⟨⟨z, hzZ⟩, (T.mem_cube_iff k z x).2 ⟨hxq, ?_⟩⟩
  exact fun z' hz'Z hlt hxq' ↦ hzmin z' ⟨hz'Z, hxq'⟩ hlt

theorem ball_subset_cube (T : NetTree X) {k : ℤ} {z : X} (hz : z ∈ centers T k) :
    ball z ((1 / 3) * scale ^ k) ⊆ T.cube k z := fun x hx ↦
  (T.mem_cube_iff k z x).2 ⟨ball_subset_closedCube T hz hx, fun _ hz'Z hlt ↦
    Set.disjoint_left.1 (disjoint_ball_closedCube T hz fun h ↦ T.treeLT_irrefl k z (h ▸ hlt)) hx⟩

theorem cube_subset_ball (T : NetTree X) (k : ℤ) (z : X) : T.cube k z ⊆ ball z (2 * scale ^ k) :=
  sdiff_subset.trans (closedCube_subset_ball T k z)

theorem cube_subset_parent (T : NetTree X) {k : ℤ} {w : X} (hw : w ∈ centers T (k + 1)) :
    T.cube (k + 1) w ⊆ T.cube k (parentPt T k w) := fun x hx ↦ by
  rw [T.mem_cube_iff] at hx ⊢
  refine ⟨(closedCube_eq_biUnion_children T k (parentPt T k w)).symm ▸
    mem_biUnion ⟨hw, rfl⟩ hx.1, ?_⟩
  intro z' hz'Z hlt hxq'
  obtain ⟨w', ⟨hw'Z, hpw'⟩, hxw'⟩ := mem_iUnion₂.1 ((closedCube_eq_biUnion_children T k z') ▸ hxq')
  exact hx.2 w' hw'Z (T.treeLT_of_parent (hpw'.symm ▸ hlt)) hxw'

theorem cube_subset_ancestor (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ centers T (k + n) → T.cube (k + n) w ⊆ T.cube k (ancestor T k n w)
  | 0, _, _ => by simp
  | n + 1, w, hw => by
    rw [show k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 by omega] at hw ⊢
    exact (T.cube_subset_parent hw).trans (T.cube_subset_ancestor k n (parent_mem T _ hw))

end TauCeti.DyadicSystem.Construction.NetTree
