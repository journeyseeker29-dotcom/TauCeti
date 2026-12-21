/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.RandomWalk

/-!
# Connected-component restriction and T. Lyons's criterion for transience

Given an electrical network `N : ElectricalNetwork V` and a base vertex `a : V`, we define the
restriction `N.component a` to the connected component `{x : V // N.graph.Reachable a x}` of `a`
and the zero-extension `N.extendComponentFlow a i` of a flow from that component back to `V`.

Restricting to `N.component a` removes the global connectedness and infiniteness assumptions from
Lyons–Peres Theorem 2.3, yielding T. Lyons's criterion (Lyons–Peres Theorem 2.11): on any locally
finite electrical network on a countable vertex type, the random walk is transient at `a` iff
there exists a unit flow from `a` to infinity of finite energy.

## Main definitions

* `TauCeti.ElectricalNetwork.component`: the restriction of `N` to the connected component of
  `a` in `N.graph`.
* `TauCeti.ElectricalNetwork.extendComponentFlow`: the zero-extension of a flow on
  `N.component a` to all of `V`.

## Main results

* `TauCeti.ElectricalNetwork.exists_flowEnergyToInfty_lt_top`: transience of `N.randomWalk` at
  `a` yields a finite-energy unit flow from `a` to infinity.
* `TauCeti.ElectricalNetwork.isTransient_randomWalk_iff_exists_flowEnergyToInfty_lt_top`:
  T. Lyons's criterion characterizing transience at `a` by the existence of a finite-energy unit
  flow from `a` to infinity.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.2, Theorem 2.11.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Restriction to a connected component -/

/-- The restriction of `N` to the connected component of `a` in `N.graph`. -/
def component (a : V) : ElectricalNetwork {x : V // N.graph.Reachable a x} where
  cond x y := N.cond x.val y.val
  symm x y := N.symm x.val y.val
  nonneg x y := N.nonneg x.val y.val

/-- Conductances in `N.component a` agree with those in `N`. -/
@[simp]
theorem component_cond (a : V) (x y : {x : V // N.graph.Reachable a x}) :
    (N.component a).cond x y = N.cond x.val y.val := (rfl)

/-- Local finiteness is inherited by `N.component a`. -/
theorem IsLocallyFinite.component {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (a : V) : (N.component a).IsLocallyFinite :=
  (N.component a).isLocallyFinite_def.2 fun x =>
    (N.isLocallyFinite_def.1 hlf x.val).preimage Subtype.val_injective.injOn

/-- The graph of `N.component a` is connected. -/
theorem component_connected (a : V) : (N.component a).graph.Connected := by
  have hwalk : ∀ (y z : V) (hy : N.graph.Reachable a y) (q : N.graph.Walk y z),
      (N.component a).graph.Reachable ⟨y, hy⟩ ⟨z, hy.trans q.reachable⟩ := by
    intro y z hy q
    induction q with
    | nil => exact .refl _
    | @cons s t r hst q' ihq =>
      have ht : N.graph.Reachable a t := hy.trans hst.reachable
      have hadj : (N.component a).graph.Adj ⟨s, hy⟩ ⟨t, ht⟩ := by
        rw [graph_adj]
        have h := N.graph_adj.1 hst
        exact ⟨fun hEq => h.1 (congrArg Subtype.val hEq), h.2⟩
      exact hadj.reachable.trans (ihq ht)
  have hreach : ∀ x : {x : V // N.graph.Reachable a x},
      (N.component a).graph.Reachable ⟨a, .refl a⟩ x := fun ⟨x, hx⟩ =>
    let ⟨p⟩ := hx; hwalk a x (.refl a) p
  have _ : Nonempty {x : V // N.graph.Reachable a x} := ⟨⟨a, .refl a⟩⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

/-- The vertex weight in `N.component a` equals the vertex weight in `N`. -/
theorem component_vertexWeight {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (a : V) (x : {x : V // N.graph.Reachable a x}) :
    (N.component a).vertexWeight x = N.vertexWeight x.val := by
  classical
  have hfin := N.isLocallyFinite_def.1 hlf x.val
  have hfin' := (N.component a).isLocallyFinite_def.1 (hlf.component a) x
  rw [vertexWeight_eq_sum (S := hfin'.toFinset) fun y hy => hfin'.mem_toFinset.2 hy,
    vertexWeight_eq_sum (S := hfin.toFinset) fun y hy => hfin.mem_toFinset.2 hy]
  refine Finset.sum_nbij Subtype.val (fun y hy => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ?_) (fun _ _ => rfl)
  · exact hfin.mem_toFinset.2 (hfin'.mem_toFinset.1 hy)
  · have hpos : 0 < N.cond x.val y := (N.nonneg x.val y).lt_of_ne' (hfin.mem_toFinset.1 hy)
    have hyr : N.graph.Reachable a y := x.property.trans (N.reachable_of_cond_pos hpos)
    exact ⟨⟨y, hyr⟩, hfin'.mem_toFinset.2 (hfin.mem_toFinset.1 hy), rfl⟩

/-- The `n`-step transition probabilities of `(N.component a).randomWalk` agree with those of
`N.randomWalk` on the component of `a`. -/
theorem component_randomWalk_pow [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (a : V) (n : ℕ) (x y : {x : V // N.graph.Reachable a x}) :
    ((N.component a).randomWalk ^ n) x {y} = (N.randomWalk ^ n) x.val {y.val} := by
  -- One-step transition probabilities agree on the component of `a`.
  have h1 : ∀ u v : {x : V // N.graph.Reachable a x},
      (N.component a).randomWalk u {v} = N.randomWalk u.val {v.val} := fun u v => by
    have hlf' := hlf.component a
    have hw := component_vertexWeight hlf a u
    rcases (N.vertexWeight_nonneg u.val).eq_or_lt with h0 | hpos
    · rw [randomWalk_apply_of_vertexWeight_eq_zero hlf' (hw.trans h0.symm),
        randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : u.val ≠ v.val := fun h => huv (Subtype.ext h)
        simp [huv, hne]
    · rw [randomWalk_apply_singleton (by rwa [hw]), randomWalk_apply_singleton hpos, hw,
        component_cond]
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_apply, Kernel.one_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      simp [hxy, hne]
  | succ n ih =>
    -- Expand `(n + 1)`-step transitions; states outside the component cannot step into `y`.
    rw [pow_succ', pow_succ', Kernel.mul_def, Kernel.mul_def,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
      Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
      lintegral_countable', lintegral_countable']
    simp_rw [mul_comm ((N.component a).randomWalk _ _), mul_comm (N.randomWalk _ _)]
    have hzero : ∀ z : V, ¬ N.graph.Reachable a z → N.randomWalk z {y.val} = 0 := fun z hz => by
      rcases (N.vertexWeight_nonneg z).eq_or_lt with h0 | hpos
      · rw [randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        have hne : z ≠ y.val := fun h => hz (h ▸ y.property)
        simp [hne]
      · have hc0 : N.cond z y.val = 0 := by
          by_contra hne
          exact hz (y.property.trans (N.reachable_of_cond_pos ((N.nonneg y.val z).lt_of_ne'
            (by rwa [N.symm]))))
        rw [randomWalk_apply_singleton hpos, hc0, zero_div, ENNReal.ofReal_zero]
    rw [← tsum_subtype_eq_of_support_subset (s := {z : V | N.graph.Reachable a z})
      (f := fun z => (N.randomWalk ^ n) x.val {z} * N.randomWalk z {y.val}) fun z hz => by
        by_contra hnr
        exact hz (by simp [hzero z hnr])]
    exact tsum_congr fun z => by rw [ih x z, h1 z y]

/-! ### Extending a flow from a connected component -/

/-- Zero-extension of a flow on `N.component a` to all of `V`. -/
noncomputable def extendComponentFlow (a : V)
    (i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ) :
    V → V → ℝ := by
  classical
  exact fun x y =>
    if hx : N.graph.Reachable a x then
      if hy : N.graph.Reachable a y then i ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else 0

/-- On vertices reachable from `a`, `N.extendComponentFlow a i` agrees with `i`. -/
@[simp]
theorem extendComponentFlow_of_reachable {N : ElectricalNetwork V} {a : V}
    {i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ}
    {x y : V} (hx : N.graph.Reachable a x) (hy : N.graph.Reachable a y) :
    N.extendComponentFlow a i x y = i ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [extendComponentFlow, hx, hy]

/-- Outside the connected component of `a` in the first argument, `N.extendComponentFlow a i`
vanishes. -/
@[simp]
theorem extendComponentFlow_of_not_reachable_left {N : ElectricalNetwork V} {a : V}
    {i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ}
    {x y : V} (hx : ¬ N.graph.Reachable a x) :
    N.extendComponentFlow a i x y = 0 := by
  simp [extendComponentFlow, hx]

/-- Outside the connected component of `a` in the second argument, `N.extendComponentFlow a i`
vanishes. -/
@[simp]
theorem extendComponentFlow_of_not_reachable_right {N : ElectricalNetwork V} {a : V}
    {i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ}
    {x y : V} (hy : ¬ N.graph.Reachable a y) :
    N.extendComponentFlow a i x y = 0 := by
  by_cases hx : N.graph.Reachable a x
  · simp [extendComponentFlow, hx, hy]
  · exact extendComponentFlow_of_not_reachable_left hx

/-- Zero-extension of a unit flow on `N.component a` is a unit flow on `N`. -/
theorem isUnitFlowToInfty_extendComponentFlow {N : ElectricalNetwork V} {a : V}
    {i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ}
    (hi : (N.component a).IsUnitFlowToInfty ⟨a, .refl a⟩ i) :
    N.IsUnitFlowToInfty a (N.extendComponentFlow a i) := by
  classical
  have hsum : ∀ x (hx : N.graph.Reachable a x),
      ∑ᶠ y, N.extendComponentFlow a i x y = ∑ᶠ y, i ⟨x, hx⟩ y := fun x hx => by
    have heq : (fun y : {y : V // N.graph.Reachable a y} => i ⟨x, hx⟩ y) =
        fun y : {y : V // N.graph.Reachable a y} => N.extendComponentFlow a i x y.val := by
      ext y; exact (extendComponentFlow_of_reachable hx y.property).symm
    rw [heq, finsum_subtype_eq_finsum_cond (p := N.graph.Reachable a)
      (f := N.extendComponentFlow a i x)]
    symm
    refine finsum_congr fun y => ?_
    by_cases hy : N.graph.Reachable a y
    · simp [hy]
    · simp [hy]
  exact
    { antisymm := fun x y => by
        by_cases hx : N.graph.Reachable a x
        · by_cases hy : N.graph.Reachable a y
          · rw [extendComponentFlow_of_reachable hx hy, extendComponentFlow_of_reachable hy hx,
              hi.antisymm]
          · rw [extendComponentFlow_of_not_reachable_right hy,
              extendComponentFlow_of_not_reachable_left hy, neg_zero]
        · rw [extendComponentFlow_of_not_reachable_left hx,
            extendComponentFlow_of_not_reachable_right hx, neg_zero]
      support := fun x y hc => by
        by_cases hx : N.graph.Reachable a x
        · by_cases hy : N.graph.Reachable a y
          · rw [extendComponentFlow_of_reachable hx hy]; exact hi.support ⟨x, hx⟩ ⟨y, hy⟩ hc
          · exact extendComponentFlow_of_not_reachable_right hy
        · exact extendComponentFlow_of_not_reachable_left hx
      node := fun x hxa => by
        by_cases hx : N.graph.Reachable a x
        · rw [hsum x hx]; exact hi.node ⟨x, hx⟩ fun h => hxa (congrArg Subtype.val h)
        · simp [extendComponentFlow_of_not_reachable_left hx]
      strength := by rw [hsum a (.refl a)]; exact hi.strength }

/-- Zero-extension of a flow on `N.component a` preserves its energy. -/
theorem flowEnergyToInfty_extendComponentFlow {N : ElectricalNetwork V} {a : V}
    (i : {x : V // N.graph.Reachable a x} → {x : V // N.graph.Reachable a x} → ℝ) :
    N.flowEnergyToInfty (N.extendComponentFlow a i) = (N.component a).flowEnergyToInfty i := by
  classical
  rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := {x : V | N.graph.Reachable a x}) fun x hx => by
    by_contra hnr
    exact hx (by simp [extendComponentFlow_of_not_reachable_left hnr])]
  refine tsum_congr fun x => ?_
  rw [← tsum_subtype_eq_of_support_subset (s := {y : V | N.graph.Reachable a y}) fun y hy => by
    by_contra hnr
    exact hy (by simp [extendComponentFlow_of_not_reachable_right hnr])]
  refine tsum_congr fun y => ?_
  rw [extendComponentFlow_of_reachable x.property y.property, component_cond]
  -- Subtype eta: `⟨x.val, x.property⟩ = x` and `⟨y.val, y.property⟩ = y`.
  rfl

/-! ### T. Lyons's criterion -/

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

/-- **T. Lyons's criterion, transience direction (Lyons–Peres, §2.2, Theorem 2.11)**: on a locally
finite network on a countable vertex type (neither connected nor infinite is assumed), if the random
walk is transient at `a`, there is a unit flow from `a` to infinity of finite energy. -/
theorem exists_flowEnergyToInfty_lt_top {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} (ha : N.randomWalk.IsTransient a) :
    ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < ∞ := by
  let C := {x : V // N.graph.Reachable a x}
  let NK := N.component a
  let aC : C := ⟨a, .refl a⟩
  have hlfC : NK.IsLocallyFinite := hlf.component a
  have hconnC : NK.graph.Connected := N.component_connected a
  have hpow : ∀ n, (NK.randomWalk ^ n) aC {aC} = (N.randomWalk ^ n) a {a} :=
    fun n => component_randomWalk_pow hlf a n aC aC
  have haC : NK.randomWalk.IsTransient aC := by
    rw [ProbabilityTheory.Kernel.isTransient_iff,
      ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top] at ha ⊢
    simp_rw [hpow]; exact ha
  have hinfC : Infinite C := by
    by_contra hnot
    have _ : Finite C := not_infinite_iff_finite.1 hnot
    have _ := isIrreducible_randomWalk hlfC hconnC.preconnected
    exact (ProbabilityTheory.Kernel.isTransient_iff.1 haC)
      (ProbabilityTheory.Kernel.isRecurrent_of_finite aC)
  have hR_lt : NK.resistanceToInfty aC < ∞ :=
    (isTransient_randomWalk_iff_resistanceToInfty_lt_top hlfC hconnC.preconnected aC).1 haC
  obtain ⟨i, hi, hEi, -, -⟩ := exists_currentToInfty.{_, 0} hlfC hconnC hR_lt.ne
  exact ⟨N.extendComponentFlow a i, isUnitFlowToInfty_extendComponentFlow hi,
    (flowEnergyToInfty_extendComponentFlow i).trans_lt (hEi.trans_lt hR_lt)⟩

/-- **T. Lyons's criterion (Lyons–Peres, §2.2, Theorem 2.11)**: on a locally finite network on a
countable vertex type, the random walk is transient at `a` iff there exists a unit flow from `a`
to infinity of finite energy. -/
theorem isTransient_randomWalk_iff_exists_flowEnergyToInfty_lt_top {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (a : V) :
    N.randomWalk.IsTransient a ↔ ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < ∞ := by
  classical
  refine ⟨exists_flowEnergyToInfty_lt_top hlf, ?_⟩
  rintro ⟨θ, hθ, hE⟩
  let C := {x : V // N.graph.Reachable a x}
  let NK := N.component a
  let aC : C := ⟨a, .refl a⟩
  let θC : C → C → ℝ := fun x y => θ x.val y.val
  have hlfC : NK.IsLocallyFinite := hlf.component a
  have hconnC : NK.graph.Connected := N.component_connected a
  -- Restrict `θ` to the connected component of `a`; no flow crosses out of the component.
  have hsum : ∀ x : C, ∑ᶠ y : C, θC x y = ∑ᶠ y : V, θ x.val y := fun x => by
    rw [finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun y => ?_
    by_cases hy : N.graph.Reachable a y
    · simp [hy]
    · have hc0 : N.cond x.val y = 0 := by
        by_contra hne
        exact hy (x.property.trans (N.reachable_of_cond_pos ((N.nonneg x.val y).lt_of_ne' hne)))
      simp [hy, hθ.support x.val y hc0]
  have hθC : NK.IsUnitFlowToInfty aC θC :=
    { antisymm := fun x y => hθ.antisymm x.val y.val
      support := fun x y hc => hθ.support x.val y.val hc
      node := fun x hx => (hsum x).trans (hθ.node x.val fun h => hx (Subtype.ext h))
      strength := (hsum aC).trans hθ.strength }
  have _ : Infinite C := hθC.infinite
  have hEC : NK.flowEnergyToInfty θC ≤ N.flowEnergyToInfty θ := by
    rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
    refine ENNReal.div_le_div_right ?_ 2
    refine (tsum_le_tsum fun x : C => tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun y : V => ENNReal.ofReal (θ x.val y ^ 2 / N.cond x.val y))).trans ?_
    exact tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun x : V => ∑' y : V, ENNReal.ofReal (θ x y ^ 2 / N.cond x y))
  have haC : NK.randomWalk.IsTransient aC :=
    (isTransient_randomWalk_iff_resistanceToInfty_lt_top hlfC hconnC.preconnected aC).2
      ((resistanceToInfty_le_flowEnergyToInfty hlfC hθC).trans_lt (hEC.trans_lt hE))
  have hpow : ∀ n, (NK.randomWalk ^ n) aC {aC} = (N.randomWalk ^ n) a {a} :=
    fun n => component_randomWalk_pow hlf a n aC aC
  rw [ProbabilityTheory.Kernel.isTransient_iff,
    ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top] at haC ⊢
  simp_rw [← hpow]; exact haC

end TauCeti.ElectricalNetwork
