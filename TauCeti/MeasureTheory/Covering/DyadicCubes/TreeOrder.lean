/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.MeasureTheory.Covering.DyadicCubes.ClosedCubes
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.PiLex

/-!
# Tree order and nested partitions in a net tree

The closed cubes `closedCube T k z` of a net tree `T` cover the space at every level `k`, but they
overlap. This file makes them disjoint without losing the nesting of the levels. It orders the
points of every level by a strict total order `treeLT T k` that is compatible with the parent map,
and removes from each closed cube the closed cubes of the smaller centres of its level. The
resulting cubes `cube T k z` are the cubes of the dyadic system.

The order compares two points first by the trees they lie in, that is by the germs at `-∞` of their
sequences of ancestors, and inside one tree by the last level at which their ancestors differ.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.treeLT_of_parentPt`: if the parent of `w₁` precedes the
  parent of `w₂`, then `w₁` precedes `w₂`.
* `TauCeti.DyadicSystem.Construction.NetTree.pairwiseDisjoint_cube`,
  `TauCeti.DyadicSystem.Construction.NetTree.iUnion_cube`: the cubes `cube T k z`, for
  `z ∈ centers T k`, are pairwise disjoint and cover `X`.
* `TauCeti.DyadicSystem.Construction.NetTree.cube_subset_ancestor`: `cube T (k + n) w` is contained
  in `cube T k (ancestor T k n w)`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

set_option linter.style.haveILetI false

open Filter Metric Set

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-! ### The order -/

/-- The tree of the point `z` of level `k`: the germ, as `m → ∞`, of its ancestor at level `-m`. -/
private noncomputable def treeGerm (T : NetTree X δ) (k : ℤ) (z : X) : Germ (atTop : Filter ℕ) X :=
  Germ.ofFun fun m : ℕ ↦ ancestor T (-(m : ℤ)) (k + m).toNat z

/-- `treeGerm` is the germ of the ancestors at the levels `-m`. -/
private theorem treeGerm_def (T : NetTree X δ) (k : ℤ) (z : X) :
    T.treeGerm k z =
      ((fun m : ℕ ↦ ancestor T (-(m : ℤ)) (k + m).toNat z : ℕ → X) : Germ (atTop : Filter ℕ) X) :=
  rfl

/-- Two points lie in the same tree exactly when their ancestors agree at all sufficiently coarse
levels. -/
private theorem treeGerm_eq_treeGerm_iff (T : NetTree X δ) (k k' : ℤ) (x y : X) :
    T.treeGerm k x = T.treeGerm k' y ↔ ∀ᶠ m : ℕ in atTop,
      ancestor T (-(m : ℤ)) (k + m).toNat x = ancestor T (-(m : ℤ)) (k' + m).toNat y :=
  treeGerm_def T k x ▸ treeGerm_def T k' y ▸ Germ.coe_eq

/-- A point lies in the same tree as its parent. -/
private theorem treeGerm_parentPt (T : NetTree X δ) (k : ℤ) (w : X) :
    T.treeGerm k (parentPt T k w) = T.treeGerm (k + 1) w := by
  refine (T.treeGerm_eq_treeGerm_iff k (k + 1) _ _).2
    (eventually_atTop.2 ⟨(-k).toNat, fun m hm ↦ ?_⟩)
  rw [show (k + 1 + (m : ℤ)).toNat = (k + (m : ℤ)).toNat + 1 by omega, ancestor_succ,
    show -(m : ℤ) + ((k + (m : ℤ)).toNat : ℤ) = k by omega]

/-- Two points of one level and one tree have a common ancestor. -/
private theorem exists_ancestor_eq (T : NetTree X δ) {k : ℤ} {x y : X}
    (h : T.treeGerm k x = T.treeGerm k y) :
    ∃ n : ℕ, ancestor T (k - n) n x = ancestor T (k - n) n y := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((T.treeGerm_eq_treeGerm_iff k k x y).1 h)
  obtain ⟨m, hm, hkm⟩ : ∃ m : ℕ, M ≤ m ∧ (-k).toNat ≤ m :=
    ⟨max M (-k).toNat, le_max_left _ _, le_max_right _ _⟩
  refine ⟨(k + m).toNat, ?_⟩
  rw [show k - ((k + (m : ℤ)).toNat : ℤ) = -(m : ℤ) by omega]
  exact hM m hm

/-- The ancestors of two points agree at all levels below one at which they agree. -/
private theorem ancestor_eq_of_le (T : NetTree X δ) (k : ℤ) {x y : X} {n m : ℕ} (hnm : n ≤ m)
    (h : ancestor T (k - n) n x = ancestor T (k - n) n y) :
    ancestor T (k - m) m x = ancestor T (k - m) m y := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + n := ⟨m - n, by omega⟩
  rw [ancestor_add, ancestor_add, show k - ((d + n : ℕ) : ℤ) + (d : ℤ) = k - (n : ℤ) by omega, h]

/-- The `(n + 1)`-step ancestor of `w` is the `n`-step ancestor of its parent. -/
private theorem ancestor_sub_succ (T : NetTree X δ) (k : ℤ) (n : ℕ) (w : X) :
    ancestor T (k + 1 - (n + 1 : ℕ)) (n + 1) w = ancestor T (k - n) n (parentPt T k w) := by
  rw [show k + 1 - ((n + 1 : ℕ) : ℤ) = k - (n : ℤ) by omega, ancestor_succ,
    show k - (n : ℤ) + (n : ℤ) = k by omega]

/-- The key of the point `z` of level `k`: its tree, together with its sequence of ancestors. -/
private noncomputable def treeKey (T : NetTree X δ) (k : ℤ) (z : X) :
    Lex (Germ (atTop : Filter ℕ) X × Colex (ℕ → X)) :=
  toLex (T.treeGerm k z, toColex fun n : ℕ ↦ ancestor T (k - n) n z)

/-- The order on the keys: the lexicographic order induced by the well-orders of the trees and of
the points. The colexicographic order on `Colex (ℕ → X)` is a partial order, and it is the order
`Pi.Lex (· > ·)` on the ancestor sequences. -/
@[instance_reducible]
private noncomputable def treeKeyOrder (X : Type*) :
    Preorder (Lex (Germ (atTop : Filter ℕ) X × Colex (ℕ → X))) :=
  letI := IsWellOrder.linearOrder (WellOrderingRel (α := Germ (atTop : Filter ℕ) X))
  letI := IsWellOrder.linearOrder (WellOrderingRel (α := X))
  inferInstance

/-- The tree order on the points of level `k`: points of different trees are compared by a
well-order of the trees, and points of one tree by a well-order of their ancestors at the coarsest
level at which these differ. It is the lexicographic order on the keys `treeKey T k`, whose second
component carries the colexicographic order. -/
def treeLT (T : NetTree X δ) (k : ℤ) (x y : X) : Prop :=
  letI := treeKeyOrder X
  T.treeKey k x < T.treeKey k y

/-- The tree order is a strict order. -/
instance isStrictOrder_treeLT (T : NetTree X δ) (k : ℤ) : IsStrictOrder X (T.treeLT k) :=
  letI := treeKeyOrder X
  { irrefl := fun x h ↦ lt_irrefl (T.treeKey k x) h
    trans := fun _ _ _ hxy hyz ↦ lt_trans hxy hyz }

/-- The comparison of two keys, in terms of trees and ancestors. -/
private theorem treeKey_lt_iff (T : NetTree X δ) (k : ℤ) (x y : X) :
    letI := treeKeyOrder X
    T.treeKey k x < T.treeKey k y ↔
      WellOrderingRel (T.treeGerm k x) (T.treeGerm k y) ∨
        T.treeGerm k x = T.treeGerm k y ∧
          ∃ n : ℕ, (∀ m : ℕ, n < m → ancestor T (k - m) m x = ancestor T (k - m) m y) ∧
            WellOrderingRel (ancestor T (k - n) n x) (ancestor T (k - n) n y) := by
  letI iG := IsWellOrder.linearOrder (WellOrderingRel (α := Germ (atTop : Filter ℕ) X))
  letI iX := IsWellOrder.linearOrder (WellOrderingRel (α := X))
  have hg (a b : Germ (atTop : Filter ℕ) X) :
      @LT.lt _ iG.toLT a b ↔ WellOrderingRel a b := Iff.rfl
  have hx (a b : X) : @LT.lt _ iX.toLT a b ↔ WellOrderingRel a b := Iff.rfl
  let key : Lex (Germ (atTop : Filter ℕ) X × Colex (ℕ → X)) →
      Lex (Germ (atTop : Filter ℕ) X × Colex (ℕ → X)) → Prop :=
    Prod.Lex (@LT.lt _ iG.toLT) (Pi.Lex (· > ·) (fun (_ : ℕ) (a b : X) ↦ @LT.lt X iX.toLT a b))
  have hleft : T.treeKey k x < T.treeKey k y ↔
      key (T.treeKey k x) (T.treeKey k y) := by
    dsimp only [treeKeyOrder, key]
    rfl
  refine hleft.trans ?_
  change Prod.Lex (@LT.lt _ iG.toLT) (Pi.Lex (· > ·) (fun (_ : ℕ) (a b : X) ↦ @LT.lt X iX.toLT a b))
      (T.treeGerm k x, toColex fun n : ℕ ↦ ancestor T (k - n) n x)
      (T.treeGerm k y, toColex fun n : ℕ ↦ ancestor T (k - n) n y) ↔ _
  rw [Prod.lex_iff]
  exact or_congr (hg _ _) (and_congr Iff.rfl (exists_congr fun n ↦
    and_congr Iff.rfl (hx _ _)))

/-- The tree order is total: of two different points of a level, one precedes the other. -/
theorem treeLT_or_treeLT_of_ne (T : NetTree X δ) (k : ℤ) {x y : X} (hne : x ≠ y) :
    T.treeLT k x y ∨ T.treeLT k y x := by
  unfold treeLT
  rcases trichotomous_of WellOrderingRel (T.treeGerm k x) (T.treeGerm k y) with h | h | h
  · exact Or.inl ((T.treeKey_lt_iff k x y).2 (Or.inl h))
  · obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun n : ℕ ↦ ancestor T (k - n) n x = ancestor T (k - n) n y)
      (by simpa using hne) (T.exists_ancestor_eq h)
    have H (m : ℕ) (hm : n < m) : ancestor T (k - m) m x = ancestor T (k - m) m y :=
      T.ancestor_eq_of_le k (Nat.succ_le_iff.2 hm) hn'
    rcases trichotomous_of WellOrderingRel (ancestor T (k - n) n x) (ancestor T (k - n) n y)
      with h' | h' | h'
    · exact Or.inl ((T.treeKey_lt_iff k x y).2 (Or.inr ⟨h, n, H, h'⟩))
    · exact absurd h' hn
    · exact Or.inr ((T.treeKey_lt_iff k y x).2
        (Or.inr ⟨h.symm, n, fun m hm ↦ (H m hm).symm, h'⟩))
  · exact Or.inr ((T.treeKey_lt_iff k y x).2 (Or.inl h))

/-- The tree order is a strict total order. -/
instance isStrictTotalOrder_treeLT (T : NetTree X δ) (k : ℤ) :
    IsStrictTotalOrder X (T.treeLT k) where
  trichotomous x y hxy hyx := by
    by_contra hne
    exact (T.treeLT_or_treeLT_of_ne k hne).elim hxy hyx

/-- **Compatibility with the parent map:** if the parent of `w₁` precedes the parent of `w₂`, then
`w₁` precedes `w₂`. -/
theorem treeLT_of_parentPt (T : NetTree X δ) {k : ℤ} {w₁ w₂ : X}
    (h : T.treeLT k (parentPt T k w₁) (parentPt T k w₂)) : T.treeLT (k + 1) w₁ w₂ := by
  unfold treeLT at h ⊢
  have h := (T.treeKey_lt_iff k (parentPt T k w₁) (parentPt T k w₂)).1 h
  refine (T.treeKey_lt_iff (k + 1) w₁ w₂).2 ?_
  rcases h with h | ⟨e, n, h, H⟩
  · refine Or.inl ?_
    rwa [treeGerm_parentPt, treeGerm_parentPt] at h
  · refine Or.inr ⟨?_, n + 1, fun m hm ↦ ?_, ?_⟩
    · have e : T.treeGerm k (parentPt T k w₁) = T.treeGerm k (parentPt T k w₂) := e
      rwa [treeGerm_parentPt, treeGerm_parentPt] at e
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have := h j (by omega)
      rwa [ancestor_sub_succ, ancestor_sub_succ]
    · rwa [ancestor_sub_succ, ancestor_sub_succ]

/-- A finite nonempty set has an element that no element of the set precedes in the tree order. -/
private theorem exists_forall_not_treeLT (T : NetTree X δ) (k : ℤ) {S : Set X} (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ z ∈ S, ∀ z' ∈ S, ¬T.treeLT k z' z := by
  obtain ⟨⟨z, hz⟩, -, hmin⟩ := WellFounded.has_min (hfin.wellFoundedOn (r := T.treeLT k)) univ
    ⟨⟨_, hne.some_mem⟩, mem_univ _⟩
  exact ⟨z, hz, fun z' hz' ↦ hmin ⟨z', hz'⟩ (mem_univ _)⟩

/-! ### The cubes -/

/-- The dyadic cube of level `k` with centre `z`: the closed cube of `z` without the closed cubes of
the centres of level `k` that precede `z` in the tree order. -/
def cube (T : NetTree X δ) (k : ℤ) (z : X) : Set X :=
  closedCube T k z \ ⋃ z' ∈ {z' ∈ centers T k | T.treeLT k z' z}, closedCube T k z'

/-- A point lies in `cube T k z` if and only if it lies in the closed cube of `z` and in no closed
cube of a centre that precedes `z`. -/
theorem mem_cube_iff (T : NetTree X δ) (k : ℤ) (z x : X) :
    x ∈ T.cube k z ↔
      x ∈ closedCube T k z ∧ ∀ z' ∈ centers T k, T.treeLT k z' z → x ∉ closedCube T k z' := by
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun z' hz' hlt hx' ↦ hn (mem_biUnion ⟨hz', hlt⟩ hx')⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun h ↦ ?_⟩
    obtain ⟨z', ⟨hz', hlt⟩, hx'⟩ := mem_iUnion₂.1 h
    exact hn z' hz' hlt hx'

/-- The cubes are measurable. -/
theorem measurableSet_cube (T : NetTree X δ) [MeasurableSpace X] [OpensMeasurableSpace X] (k : ℤ)
    (z : X) : MeasurableSet (T.cube k z) :=
  (isClosed_closedCube T k z).measurableSet.diff
    (MeasurableSet.biUnion ((countable_centers T k).mono fun _ h ↦ h.1)
      fun z' _ ↦ (isClosed_closedCube T k z').measurableSet)

/-- The cubes of one level are pairwise disjoint. -/
theorem pairwiseDisjoint_cube (T : NetTree X δ) (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun z : centers T k ↦ T.cube k z.val) := fun z₁ z₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ := (T.mem_cube_iff k z₁ x).1 hx₁
  have h₂ := (T.mem_cube_iff k z₂ x).1 hx₂
  rcases T.treeLT_or_treeLT_of_ne k (x := z₁.val) (y := z₂.val) (fun h ↦ hne (Subtype.ext h))
    with h | h
  · exact h₂.2 z₁.val z₁.property h h₁.1
  · exact h₁.2 z₂.val z₂.property h h₂.1

/-- The cubes of one level cover `X`. -/
theorem iUnion_cube (T : NetTree X scale) (k : ℤ) : (⋃ z : centers T k, T.cube k z.val) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨z, ⟨hz, hxz⟩, hmin⟩ :=
    T.exists_forall_not_treeLT k (finite_mem_closedCube T k x) (exists_mem_closedCube T k x)
  exact mem_iUnion.2 ⟨⟨z, hz⟩, (T.mem_cube_iff k z x).2
    ⟨hxz, fun z' hz' hlt hxz' ↦ hmin z' ⟨hz', hxz'⟩ hlt⟩⟩

/-- For `z ∈ centers T k`, the ball of radius `scale ^ k / 3` around `z` lies in `cube T k z`. -/
theorem ball_subset_cube (T : NetTree X scale) {k : ℤ} {z : X} (hz : z ∈ centers T k) :
    ball z ((1 / 3) * scale ^ k) ⊆ T.cube k z := fun x hx ↦ by
  refine (T.mem_cube_iff k z x).2 ⟨ball_subset_closedCube T hz hx, fun z' _ hlt ↦ ?_⟩
  refine Set.disjoint_left.1 (disjoint_ball_closedCube T hz fun h ↦ ?_) hx
  exact irrefl_of (T.treeLT k) z (by rwa [h] at hlt)

/-- The cube `cube T k z` lies in the ball of radius `2 * scale ^ k` around `z`. -/
theorem cube_subset_ball (T : NetTree X scale) (k : ℤ) (z : X) :
    T.cube k z ⊆ ball z (2 * scale ^ k) := fun x hx ↦
  closedCube_subset_ball T k z ((T.mem_cube_iff k z x).1 hx).1

/-- Only centres have a nonempty closed cube. -/
private theorem mem_centers_of_mem_closedCube (T : NetTree X δ) {k : ℤ} {x z : X}
    (hx : x ∈ closedCube T k z) : z ∈ centers T k := by
  rw [closedCube_def] at hx
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨n, hwn, rfl⟩ := mem_iUnion.1 hw
  exact ancestor_mem T k n hwn

/-- A cube lies in the cube of the parent of its centre. -/
theorem cube_subset_parentPt (T : NetTree X scale) (k : ℤ) (w : X) :
    T.cube (k + 1) w ⊆ T.cube k (parentPt T k w) := fun x hx ↦ by
  rw [mem_cube_iff] at hx ⊢
  have hw : w ∈ centers T (k + 1) := T.mem_centers_of_mem_closedCube hx.1
  refine ⟨?_, fun z' _ hlt hxz' ↦ ?_⟩
  · rw [closedCube_eq_biUnion_children]
    exact mem_biUnion ⟨hw, rfl⟩ hx.1
  · rw [closedCube_eq_biUnion_children] at hxz'
    obtain ⟨w', ⟨hw', hpw'⟩, hxw'⟩ := mem_iUnion₂.1 hxz'
    exact hx.2 w' hw' (T.treeLT_of_parentPt (by rwa [hpw'])) hxw'

/-- A cube of level `k + n` lies in the cube of the `n`-step ancestor of its centre. -/
theorem cube_subset_ancestor (T : NetTree X scale) (k : ℤ) :
    ∀ (n : ℕ) (w : X), T.cube (k + n) w ⊆ T.cube k (ancestor T k n w)
  | 0, _ => by simp
  | n + 1, w => by
    rw [show k + ((n + 1 : ℕ) : ℤ) = k + (n : ℤ) + 1 by omega, ancestor_succ]
    exact (T.cube_subset_parentPt _ w).trans (T.cube_subset_ancestor k n _)

end TauCeti.DyadicSystem.Construction.NetTree
