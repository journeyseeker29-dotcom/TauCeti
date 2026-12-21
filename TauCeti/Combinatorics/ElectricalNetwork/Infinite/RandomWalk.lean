/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
import TauCeti.Probability.MarkovChain.Cylinder
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Random walks on infinite electrical networks and Green's function

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define the vertex weight `N.vertexWeight x = ∑ᶠ y, N.cond x y`, the transition law
`N.randomWalkPMF x`, and (when `V` is countable) the Markov kernel `N.randomWalk`.

We couple the random walk on a locally finite preconnected infinite network with the finite wired
networks `N.wired S` along an exhaustion of `V`, obtaining the escape probability
`(c(a) * R(a ↔ ∞))⁻¹`, the Green function identity `G(a, x) = c(x) * R(a ↔ ∞) * P_x(τ_a < ∞)`,
and Lyons–Peres Theorem 2.3 (transience iff `R(a ↔ ∞) < ∞`).

## Main definitions

* `TauCeti.ElectricalNetwork.vertexWeight`: the total conductance `∑ᶠ y, N.cond x y` at a vertex.
* `TauCeti.ElectricalNetwork.randomWalkPMF`: the transition PMF of the random walk from a vertex.
* `TauCeti.ElectricalNetwork.randomWalk`: the Markov kernel of the random walk on a countable
  vertex type.

## Main results

* `TauCeti.ElectricalNetwork.markovChainLaw_hittingAfter_one_eq_top`: on a locally finite
  preconnected network on an infinite countable type, the escape probability is
  `(c(a) * R(a ↔ ∞))⁻¹`.
* `TauCeti.ElectricalNetwork.tsum_pow_randomWalk_apply_singleton`: on a locally finite
  preconnected network on an infinite countable type, the Green function satisfies
  `G(a, x) = c(x) * R(a ↔ ∞) * P_x(τ_a < ∞)`.
* `TauCeti.ElectricalNetwork.isTransient_randomWalk_iff_resistanceToInfty_lt_top`: on a locally
  finite preconnected network on an infinite countable type, the walk is transient at `a` iff
  `N.resistanceToInfty a < ∞`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.1, Theorem 2.3, and Proposition 2.12.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Vertex weight and the random walk kernel -/

/-- The weight `c(x) = ∑ᶠ y, N.cond x y` of a vertex in a possibly infinite electrical network. -/
noncomputable def vertexWeight (x : V) : ℝ :=
  ∑ᶠ y, N.cond x y

/-- Definitional characterization of `vertexWeight`. -/
theorem vertexWeight_def (x : V) : N.vertexWeight x = ∑ᶠ y, N.cond x y := (rfl)

/-- Every vertex has nonnegative weight. -/
theorem vertexWeight_nonneg (x : V) : 0 ≤ N.vertexWeight x :=
  finsum_nonneg fun y => N.nonneg x y

/-- On a finite vertex type, `vertexWeight` agrees with `weight`. -/
theorem vertexWeight_eq_weight [Fintype V] (x : V) : N.vertexWeight x = N.weight x := by
  rw [vertexWeight_def, weight_def, finsum_eq_sum_of_fintype]

/-- `vertexWeight x` equals the sum of `N.cond x y` over any finset containing the support of
`N.cond x`. -/
theorem vertexWeight_eq_sum {N : ElectricalNetwork V} {x : V} {S : Finset V}
    (hS : Function.support (N.cond x) ⊆ (S : Set V)) :
    N.vertexWeight x = ∑ y ∈ S, N.cond x y :=
  finsum_eq_sum_of_support_subset _ hS

/-- Whenever `N.cond x` has finite support, the `ℝ≥0∞`-sum of `N.cond x y` equals
`ENNReal.ofReal (N.vertexWeight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.vertexWeight x) := by
  classical
  have hsupp : Function.support (fun y => ENNReal.ofReal (N.cond x y)) ⊆ hfin.toFinset := by
    intro y hy
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy
    exact hfin.mem_toFinset.2 hy.ne'
  rw [tsum_eq_sum (s := hfin.toFinset) fun y hy => by
        by_contra hne; exact hy (hsupp hne),
    ← ENNReal.ofReal_sum_of_nonneg fun y _ => N.nonneg x y,
    vertexWeight_eq_sum fun y hy => hfin.mem_toFinset.2 hy]

/-- On a locally finite network, the `ℝ≥0∞`-sum of `N.cond x y` equals
`ENNReal.ofReal (N.vertexWeight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_vertexWeight {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (x : V) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.vertexWeight x) :=
  tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite (N.isLocallyFinite_def.1 hlf x)

/-- On a locally finite network, a vertex with a positive-conductance pair has positive weight. -/
theorem vertexWeight_pos_of_cond_pos {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) {x y : V}
    (hxy : 0 < N.cond x y) : 0 < N.vertexWeight x := by
  classical
  have hfin := N.isLocallyFinite_def.1 hlf x
  rw [vertexWeight_eq_sum (S := hfin.toFinset) fun z hz => hfin.mem_toFinset.2 hz]
  exact Finset.sum_pos' (fun z _ => N.nonneg x z) ⟨y, hfin.mem_toFinset.2 hxy.ne', hxy⟩

/-- On a locally finite preconnected network on a nontrivial vertex type, every vertex has positive
weight. -/
theorem vertexWeight_pos_of_preconnected [Nontrivial V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (x : V) : 0 < N.vertexWeight x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hN x y
  cases p with
  | nil => exact absurd rfl hy
  | cons hadj _ => exact vertexWeight_pos_of_cond_pos hlf (N.cond_pos_of_adj hadj)

/-- On a locally finite network, the weight of `some x` in `N.wired S` equals
`N.vertexWeight x.1`. -/
theorem wired_weight_some {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) (S : Finset V)
    (x : S) : (N.wired S).weight (some x) = N.vertexWeight x.val := by
  classical
  have hfin := N.isLocallyFinite_def.1 hlf x.val
  set T : Finset V := S ∪ hfin.toFinset
  have hT : Function.support (N.cond x.val) ⊆ (T : Set V) := fun y hy =>
    Finset.mem_coe.2 (Finset.mem_union_right S (hfin.mem_toFinset.2 hy))
  have hTdiff : Function.support (N.cond x.val) \ (S : Set V) ⊆ (T : Set V) :=
    Set.sdiff_subset.trans hT
  rw [weight_def, Fintype.sum_option, add_comm, wired_cond_some_none_eq_sum S x hTdiff,
    vertexWeight_eq_sum hT]
  have hS : ∑ y : S, (N.wired S).cond (some x) (some y) = ∑ y ∈ T with y ∈ S, N.cond x.val y := by
    have hfilt : T.filter (· ∈ S) = S := by ext y; simp [T]
    rw [hfilt, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun y _ => wired_cond_some_some N S x y
  rw [hS, Finset.sum_filter_add_sum_filter_not]

/-- The transition law of the random walk from `x`: the conductances `N.cond x ·` normalized when
their sum is positive and finite, and the point mass at `x` otherwise. -/
noncomputable def randomWalkPMF (x : V) : PMF V :=
  if h : (∑' y, ENNReal.ofReal (N.cond x y)) ≠ 0 ∧ (∑' y, ENNReal.ofReal (N.cond x y)) ≠ ∞ then
    PMF.normalize (fun y => ENNReal.ofReal (N.cond x y)) h.1 h.2
  else PMF.pure x

/-- From a positive-weight vertex `x`, the transition PMF assigns mass
`N.cond x y / N.vertexWeight x` to `y`. -/
theorem randomWalkPMF_apply {N : ElectricalNetwork V} {x : V}
    (hx : 0 < N.vertexWeight x) (y : V) :
    N.randomWalkPMF x y = ENNReal.ofReal (N.cond x y / N.vertexWeight x) := by
  have hfin : (Function.support (N.cond x)).Finite := by
    by_contra hinf
    exact hx.ne' (finsum_of_infinite_support hinf)
  have hsum := tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite hfin
  have h0 : (∑' z, ENNReal.ofReal (N.cond x z)) ≠ 0 := by
    rw [hsum, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hx
  have htop : (∑' z, ENNReal.ofReal (N.cond x z)) ≠ ∞ := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  rw [randomWalkPMF, dite_eq_left ⟨h0, htop⟩, PMF.normalize_apply, hsum,
    ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv, mul_comm]

/-- On a locally finite network, the transition PMF from a zero-weight vertex is the point mass at
that vertex. -/
theorem randomWalkPMF_of_vertexWeight_eq_zero {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {x : V} (hx : N.vertexWeight x = 0) : N.randomWalkPMF x = PMF.pure x := by
  have hsum : ∑' z, ENNReal.ofReal (N.cond x z) = 0 := by
    rw [tsum_ofReal_cond_eq_ofReal_vertexWeight hlf x, hx, ENNReal.ofReal_zero]
  simp [randomWalkPMF, hsum]

/-- On a finite vertex type, `randomWalkPMF` agrees with `walkPMF`. -/
theorem randomWalkPMF_eq_walkPMF [Fintype V] (x : V) : N.randomWalkPMF x = N.walkPMF x := by
  have hlf : N.IsLocallyFinite := N.isLocallyFinite_def.2 fun _ => Set.toFinite _
  rcases (N.vertexWeight_nonneg x).eq_or_lt with hx | hx
  · rw [randomWalkPMF_of_vertexWeight_eq_zero hlf hx.symm,
      N.walkPMF_of_weight_eq_zero (by rw [← N.vertexWeight_eq_weight]; exact hx.symm)]
  · ext y
    have hxw : 0 < N.weight x := by rwa [← N.vertexWeight_eq_weight]
    rw [randomWalkPMF_apply hx, N.walkPMF_apply hxw, N.vertexWeight_eq_weight]

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

/-- The random walk of a possibly infinite network on a countable vertex type, the Markov kernel
whose row at `x` is `N.randomWalkPMF x`. -/
noncomputable def randomWalk : Kernel V V :=
  Kernel.ofPMF N.randomWalkPMF

/-- The row of the random walk at `x` is the measure of `N.randomWalkPMF x`. -/
theorem randomWalk_apply (x : V) : N.randomWalk x = (N.randomWalkPMF x).toMeasure :=
  Kernel.ofPMF_apply N.randomWalkPMF x

instance : IsMarkovKernel N.randomWalk :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF N.randomWalkPMF))

/-- From a positive-weight vertex `x`, the walk steps to `y` with probability
`N.cond x y / N.vertexWeight x`. -/
theorem randomWalk_apply_singleton {N : ElectricalNetwork V} {x : V}
    (hx : 0 < N.vertexWeight x) (y : V) :
    N.randomWalk x {y} = ENNReal.ofReal (N.cond x y / N.vertexWeight x) := by
  rw [randomWalk, Kernel.ofPMF_apply_singleton, randomWalkPMF_apply hx]

/-- On a locally finite network, from a zero-weight vertex the walk stays put. -/
theorem randomWalk_apply_of_vertexWeight_eq_zero {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {x : V} (hx : N.vertexWeight x = 0) :
    N.randomWalk x = Measure.dirac x := by
  rw [randomWalk_apply, randomWalkPMF_of_vertexWeight_eq_zero hlf hx, PMF.toMeasure_pure]

/-- On a finite vertex type, `randomWalk` agrees with `walk`. -/
theorem randomWalk_eq_walk [Fintype V] : N.randomWalk = N.walk := by
  ext x : 1
  rw [randomWalk_apply, walk_apply, randomWalkPMF_eq_walkPMF]

/-! ### Detailed balance and irreducibility -/

/-- One-step detailed balance for `N.randomWalk`: `c(x) P(x, y) = c(y) P(y, x)`. -/
theorem vertexWeight_mul_randomWalk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) (x y : V) :
    ENNReal.ofReal (N.vertexWeight x) * N.randomWalk x {y} =
      ENNReal.ofReal (N.vertexWeight y) * N.randomWalk y {x} := by
  have h1 : ∀ u v, ENNReal.ofReal (N.vertexWeight u) * N.randomWalk u {v} =
      ENNReal.ofReal (N.cond u v) := fun u v => by
    rcases (N.vertexWeight_nonneg u).eq_or_lt with hu | hu
    · have hc : N.cond u v = 0 := by
        by_contra hne
        exact (vertexWeight_pos_of_cond_pos hlf ((N.nonneg u v).lt_of_ne' hne)).ne' hu.symm
      simp [← hu, hc]
    · rw [randomWalk_apply_singleton hu, ← ENNReal.ofReal_mul hu.le, mul_div_cancel₀ _ hu.ne']
  rw [h1 x y, h1 y x, N.symm]

/-- Multi-step detailed balance for `N.randomWalk`: `c(x) Pⁿ(x, y) = c(y) Pⁿ(y, x)`. -/
theorem vertexWeight_mul_pow_randomWalk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (n : ℕ) (x y : V) :
    ENNReal.ofReal (N.vertexWeight x) * (N.randomWalk ^ n) x {y} =
      ENNReal.ofReal (N.vertexWeight y) * (N.randomWalk ^ n) y {x} := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; rfl
    · simp [pow_zero, Kernel.one_apply, Measure.dirac_apply' _ (measurableSet_singleton _), h,
        Ne.symm h]
  | succ n ih =>
    have hstep : ∀ u v, (N.randomWalk ^ (n + 1)) u {v} =
        ∑' z, (N.randomWalk ^ n) u {z} * N.randomWalk z {v} := fun u v => by
      rw [pow_succ', Kernel.mul_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
        lintegral_countable']
      simp [mul_comm]
    have hstep' : ∀ u v, (N.randomWalk ^ (n + 1)) u {v} =
        ∑' z, N.randomWalk u {z} * (N.randomWalk ^ n) z {v} := fun u v => by
      rw [pow_succ, Kernel.mul_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
        lintegral_countable']
      simp [mul_comm]
    rw [hstep x y, hstep' y x, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    calc ENNReal.ofReal (N.vertexWeight x) * ((N.randomWalk ^ n) x {z} * N.randomWalk z {y})
        = (ENNReal.ofReal (N.vertexWeight x) * (N.randomWalk ^ n) x {z}) * N.randomWalk z {y} := by
          ring
      _ = (ENNReal.ofReal (N.vertexWeight z) * (N.randomWalk ^ n) z {x}) * N.randomWalk z {y} := by
          rw [ih x z]
      _ = (N.randomWalk ^ n) z {x} * (ENNReal.ofReal (N.vertexWeight z) * N.randomWalk z {y}) := by
          ring
      _ = (N.randomWalk ^ n) z {x} * (ENNReal.ofReal (N.vertexWeight y) * N.randomWalk y {z}) := by
          rw [vertexWeight_mul_randomWalk hlf z y]
      _ = ENNReal.ofReal (N.vertexWeight y) * (N.randomWalk y {z} * (N.randomWalk ^ n) z {x}) := by
          ring

/-- On a locally finite preconnected network, the random walk is irreducible with respect to
counting measure. -/
theorem isIrreducible_randomWalk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (hN : N.graph.Preconnected) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count N.randomWalk := by
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_communicates]
  have hreach : ∀ x y : V, N.randomWalk.Reaches x y := fun x y => by
    obtain ⟨p⟩ := hN x y
    induction p with
    | nil => exact ProbabilityTheory.Kernel.Reaches.refl _
    | @cons u v w huv _ ih =>
      have hpos : 0 < N.randomWalk u {v} := by
        have hc : 0 < N.cond u v := N.cond_pos_of_adj huv
        have hw : 0 < N.vertexWeight u := vertexWeight_pos_of_cond_pos hlf hc
        rw [randomWalk_apply_singleton hw]
        exact ENNReal.ofReal_pos.2 (div_pos hc hw)
      exact (ProbabilityTheory.Kernel.reaches_of_pos hpos).trans ih
  exact fun x y => (ProbabilityTheory.Kernel.communicates_def x y).2 ⟨hreach x y, hreach y x⟩

/-! ### Coupling with the wired network -/

/-- For `x, y ∈ S`, the transition probability from `some x` to `some y` in `N.wired S` equals
the transition probability from `x.1` to `y.1` in `N`. -/
private theorem wired_walk_some_some {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] (x y : S) :
    (N.wired S).walk (some x) {some y} = N.randomWalk x.val {y.val} := by
  have hw : (N.wired S).weight (some x) = N.vertexWeight x.val := wired_weight_some hlf S x
  rcases (N.vertexWeight_nonneg x.val).eq_or_lt with h0 | hpos
  · have hw0 : (N.wired S).weight (some x) = 0 := hw.trans h0.symm
    rw [walk_apply, (N.wired S).walkPMF_of_weight_eq_zero hw0, PMF.toMeasure_pure,
      randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      simp [hxy, hne]
  · rw [(N.wired S).walk_apply_singleton (by rwa [hw]),
      randomWalk_apply_singleton hpos, hw, wired_cond_some_some]

/-- For `x ∈ S`, the transition probability from `some x` to `none` in `N.wired S` equals
the probability of stepping from `x.1` outside `S` in `N`. -/
private theorem wired_walk_some_none {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] (x : S) :
    (N.wired S).walk (some x) {none} = N.randomWalk x.val (S : Set V)ᶜ := by
  classical
  have hw : (N.wired S).weight (some x) = N.vertexWeight x.val := wired_weight_some hlf S x
  rcases (N.vertexWeight_nonneg x.val).eq_or_lt with h0 | hpos
  · -- Zero-weight vertex: both walks stay put, so neither leaves `S`.
    have hw0 : (N.wired S).weight (some x) = 0 := hw.trans h0.symm
    rw [walk_apply, (N.wired S).walkPMF_of_weight_eq_zero hw0, PMF.toMeasure_pure,
      randomWalk_apply_of_vertexWeight_eq_zero hlf h0.symm,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ S.measurableSet.compl]
    simp
  · -- Positive-weight vertex: express `(S : Set V)ᶜ` as a disjoint union of singletons.
    have hfin := N.isLocallyFinite_def.1 hlf x.val
    set T : Finset V := S ∪ hfin.toFinset
    have hTdiff : Function.support (N.cond x.val) \ (S : Set V) ⊆ (T : Set V) :=
      Set.sdiff_subset.trans fun y hy =>
        Finset.mem_coe.2 (Finset.mem_union_right S (hfin.mem_toFinset.2 hy))
    have hcompl_eq : (S : Set V)ᶜ = ⋃ y : {z : V // z ∉ S}, ({y.val} : Set V) := by
      ext y; simp
    rw [(N.wired S).walk_apply_singleton (by rwa [hw]), hw,
      wired_cond_some_none_eq_sum S x hTdiff, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun y _ => div_nonneg (N.nonneg x.val y) hpos.le,
      hcompl_eq,
      measure_iUnion (fun _ _ h => Set.disjoint_singleton.2 (fun hEq => h (Subtype.ext hEq)))
        fun _ => measurableSet_singleton _]
    -- Restrict the `tsum` to the finite support inside `T \ S`.
    let F : Finset {z : V // z ∉ S} :=
      (T.filter (fun z => z ∉ S)).attach.image fun y =>
        ⟨y.val, ((Finset.mem_filter (s := T) (p := fun z => z ∉ S)).mp y.property).2⟩
    have hsupp : Function.support (fun y : {z : V // z ∉ S} => N.randomWalk x.val {y.val}) ⊆ F := by
      intro y hy
      rw [Function.mem_support, randomWalk_apply_singleton hpos] at hy
      have hc : N.cond x.val y.val ≠ 0 := fun h => by simp [h] at hy
      have hyT : y.val ∈ T.filter (· ∉ S) :=
        Finset.mem_filter.2 ⟨Finset.mem_union_right S (hfin.mem_toFinset.2 hc), y.property⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y.val, hyT⟩, Finset.mem_attach _ _, rfl⟩)
    rw [tsum_eq_sum (s := F) fun y hy => by by_contra hne; exact hy (hsupp hne)]
    dsimp only [F]
    rw [Finset.sum_image (f := fun b : {z : V // z ∉ S} => N.randomWalk x.val {b.val})
        (g := fun y : {z // z ∈ T.filter (fun z => z ∉ S)} =>
          ⟨y.val, ((Finset.mem_filter (s := T) (p := fun z => z ∉ S)).mp y.property).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {z : V // z ∉ S} → V) h)),
      ← Finset.sum_coe_sort (T.filter (fun z => z ∉ S))]
    exact Finset.sum_congr rfl fun y _ => (randomWalk_apply_singleton hpos y.val).symm

/-- Level-`m` exit coupling: for any finite set of valid `m`-step prefixes `P`, the probability of
following some `w ∈ P` and exiting `S` at time `m + 1` in `N` equals the probability of
following `some ∘ w` and hitting `none` at time `m + 1` in `N.wired S`. -/
private theorem markovChainLaw_escape_wired_level {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (S : Finset V) [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)] {a : V} (ha : a ∈ S) (m : ℕ)
    (P : Finset (Fin (m + 1) → S)) (hP0 : ∀ w ∈ P, w 0 = ⟨a, ha⟩) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        (⋃ w ∈ P, {ω | (∀ k : Fin (m + 1), ω k.val = (w k).val) ∧ ω (m + 1) ∈ (S : Set V)ᶜ}) =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        (⋃ w ∈ P, {ω | (∀ k : Fin (m + 1), ω k.val = some (w k)) ∧
          ω (m + 1) ∈ ({none} : Set (Option S))}) := by
  have hpwN : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → V | (∀ k : Fin (m + 1), ω k.val = (w k).val) ∧
        ω (m + 1) ∈ (S : Set V)ᶜ}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Subtype.ext ((h₁.1 k).symm.trans (h₂.1 k))
  have hpwW : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → Option S | (∀ k : Fin (m + 1), ω k.val = some (w k)) ∧
        ω (m + 1) ∈ ({none} : Set (Option S))}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Option.some.inj ((h₁.1 k).symm.trans (h₂.1 k))
  rw [measure_biUnion_finset hpwN (fun w _ =>
      (measurableSet_setOf_forall_apply_eq m fun k => (w k).val).inter
        (measurable_pi_apply (m + 1) S.measurableSet.compl)),
    measure_biUnion_finset hpwW (fun w _ =>
      (measurableSet_setOf_forall_apply_eq m fun k => some (w k)).inter
        (measurable_pi_apply (m + 1) (measurableSet_singleton none)))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw0 : w 0 = ⟨a, ha⟩ := hP0 w hw
  have hNcyl := Measure.markovChainLaw_dirac_setOf_forall_apply_eq_and_mem N.randomWalk m
    (fun k => (w k).val) S.measurableSet.compl
  have hWcyl := Measure.markovChainLaw_dirac_setOf_forall_apply_eq_and_mem (N.wired S).walk m
    (fun k => some (w k)) (measurableSet_singleton none)
  simp only [hw0] at hNcyl hWcyl
  rw [hNcyl, hWcyl, wired_walk_some_none hlf S (w (Fin.last m))]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (wired_walk_some_some hlf S _ _).symm

/-- Finite set of `(m + 1)`-step vertex prefixes inside `S` starting at `a` and not returning to
`a` at positive times `≤ m`. -/
private noncomputable def avoidPrefix (S : Finset V) {a : V} (ha : a ∈ S) (m : ℕ) :
    Finset (Fin (m + 1) → S) := by
  classical
  exact Finset.univ.filter fun w => w 0 = ⟨a, ha⟩ ∧ ∀ k : Fin (m + 1), 0 < k.val → w k ≠ ⟨a, ha⟩

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- The finite-horizon stay cylinders indexed by `avoidPrefix S ha m` are antitone in `m`. -/
private theorem antitone_avoidPrefix_iUnion {α : Type*} (S : Finset V) {a : V} (ha : a ∈ S)
    (g : S → α) :
    Antitone fun m =>
      ⋃ w ∈ avoidPrefix S ha m, {ω : ℕ → α | ∀ k : Fin (m + 1), ω k.val = g (w k)} := by
  intro m₁ m₂ hle ω hω
  simp only [avoidPrefix, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  obtain ⟨w, ⟨hw0, hne⟩, hpre⟩ := hω
  exact ⟨fun k => w (Fin.castLE (Nat.succ_le_succ hle) k), ⟨hw0, fun k hk => hne _ hk⟩,
    fun k => by simpa using hpre (Fin.castLE (Nat.succ_le_succ hle) k)⟩

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- Exit events indexed by the first exit time `m + 1` are pairwise disjoint whenever the range of
`g : S → α` is disjoint from the exit set `B`. -/
private theorem pairwise_disjoint_escape_iUnion {α : Type*} (S : Finset V) {a : V} (ha : a ∈ S)
    (g : S → α) {B : Set α} (hdisj : ∀ s : S, g s ∉ B) :
    Pairwise fun m₁ m₂ => Disjoint
      (⋃ w ∈ avoidPrefix S ha m₁, {ω : ℕ → α | (∀ k : Fin (m₁ + 1), ω k.val = g (w k)) ∧
        ω (m₁ + 1) ∈ B})
      (⋃ w ∈ avoidPrefix S ha m₂, {ω : ℕ → α | (∀ k : Fin (m₂ + 1), ω k.val = g (w k)) ∧
        ω (m₂ + 1) ∈ B}) := by
  intro m₁ m₂ hne
  refine Set.disjoint_left.2 fun ω h₁ h₂ => ?_
  simp only [Set.mem_iUnion] at h₁ h₂
  obtain ⟨w₁, _, hpre₁, hex₁⟩ := h₁; obtain ⟨w₂, _, hpre₂, hex₂⟩ := h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hdisj (w₂ ⟨m₁ + 1, by omega⟩) (hpre₂ ⟨m₁ + 1, by omega⟩ ▸ hex₁)
  · exact hdisj (w₁ ⟨m₂ + 1, by omega⟩) (hpre₁ ⟨m₂ + 1, by omega⟩ ▸ hex₂)

/-- Coupling of escape probabilities: for `a ∈ S`, the probability that `N.randomWalk` started at
`a` leaves `S` before returning to `a` equals the probability that `(N.wired S).walk` started at
`some ⟨a, ha⟩` reaches `none` before returning to `some ⟨a, ha⟩`. -/
private theorem markovChainLaw_escape_wired {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)]
    {a : V} (ha : a ∈ S) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        {ω | Function.hittingAfter ω {none} 0 < Function.hittingAfter ω {some ⟨a, ha⟩} 1} := by
  classical
  let EN (m : ℕ) : Set (ℕ → V) := ⋃ w ∈ avoidPrefix S ha m,
    {ω | (∀ k : Fin (m + 1), ω k.val = (w k).val) ∧ ω (m + 1) ∈ (S : Set V)ᶜ}
  let EW (m : ℕ) : Set (ℕ → Option S) := ⋃ w ∈ avoidPrefix S ha m,
    {ω | (∀ k : Fin (m + 1), ω k.val = some (w k)) ∧ ω (m + 1) ∈ ({none} : Set (Option S))}
  -- Identify both escape events a.s. with the countable unions `⋃ m, EN m` and `⋃ m, EW m`.
  have hN_ae : markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      markovChainLaw (Measure.dirac a) N.randomWalk (⋃ m, EN m) := by
    refine measure_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero N.randomWalk a] with ω h0
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, EN, avoidPrefix, Finset.mem_filter,
      Finset.mem_univ, true_and,
      Function.hittingAfter_lt_hittingAfter_singleton_one_iff (by simp [ha] : a ∉ (S : Set V)ᶜ) h0]
    exact ⟨fun ⟨m, hpre, hexit⟩ => ⟨m, fun k => ⟨ω k.val, Classical.not_not.1 (hpre k).1⟩,
        ⟨Subtype.ext h0, fun k hk hEq => (hpre k).2 hk (congrArg Subtype.val hEq)⟩,
        fun _ => rfl, hexit⟩,
      fun ⟨m, w, ⟨_, hne⟩, hpre, hexit⟩ => ⟨m, fun k => ⟨by simp [hpre k],
        fun hk hEq => hne k hk (Subtype.ext ((hpre k).symm.trans hEq))⟩, hexit⟩⟩
  have hW_ae : markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        {ω | Function.hittingAfter ω {none} 0 < Function.hittingAfter ω {some ⟨a, ha⟩} 1} =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk (⋃ m, EW m) := by
    refine measure_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (N.wired S).walk (some ⟨a, ha⟩)] with ω h0
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, EW, avoidPrefix, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.hittingAfter_lt_hittingAfter_singleton_one_iff
        (by simp : some ⟨a, ha⟩ ∉ ({none} : Set (Option S))) h0]
    exact ⟨fun ⟨m, hpre, hexit⟩ =>
        let hsome : ∀ k : Fin (m + 1), ∃ s : S, ω k.val = some s := fun k =>
          Option.ne_none_iff_exists'.1 (hpre k).1
        ⟨m, fun k => (hsome k).choose,
          ⟨Option.some.inj ((hsome 0).choose_spec.symm.trans h0),
            fun k hk hEq => (hpre k).2 hk ((hsome k).choose_spec.trans (congrArg some hEq))⟩,
          fun k => (hsome k).choose_spec, hexit⟩,
      fun ⟨m, w, ⟨_, hne⟩, hpre, hexit⟩ => ⟨m, fun k => ⟨by simp [hpre k],
        fun hk hEq => hne k hk (Option.some.inj ((hpre k).symm.trans hEq))⟩, hexit⟩⟩
  -- Sum over disjoint first-exit times `m` and match level-by-level via `wired` coupling.
  rw [hN_ae, hW_ae,
    measure_iUnion
      (pairwise_disjoint_escape_iUnion S ha Subtype.val (B := (S : Set V)ᶜ) fun s h => h s.property)
      (fun m => MeasurableSet.biUnion (avoidPrefix S ha m).countable_toSet fun w _ =>
        (measurableSet_setOf_forall_apply_eq m fun k => (w k).val).inter
          (measurable_pi_apply (m + 1) S.measurableSet.compl)),
    measure_iUnion
      (pairwise_disjoint_escape_iUnion S ha some (B := ({none} : Set (Option S)))
        fun s => Option.some_ne_none s)
      (fun m => MeasurableSet.biUnion (avoidPrefix S ha m).countable_toSet fun w _ =>
        (measurableSet_setOf_forall_apply_eq m fun k => some (w k)).inter
          (measurable_pi_apply (m + 1) (measurableSet_singleton none)))]
  exact tsum_congr fun m => markovChainLaw_escape_wired_level hlf S ha m (avoidPrefix S ha m)
    fun w hw => by simp only [avoidPrefix, Finset.mem_filter] at hw; exact hw.2.1

/-- Level-`m` stay coupling: for any finite set of prefixes `P` starting at `⟨a, ha⟩`, the
probability of following some `w ∈ P` in `N` equals that of following `some ∘ w` in
`N.wired S`. -/
private theorem markovChainLaw_stay_wired_level {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (S : Finset V) [MeasurableSpace (Option S)]
    [MeasurableSingletonClass (Option S)] {a : V} (ha : a ∈ S) (m : ℕ)
    (P : Finset (Fin (m + 1) → S)) (hP0 : ∀ w ∈ P, w 0 = ⟨a, ha⟩) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        (⋃ w ∈ P, {ω | ∀ k : Fin (m + 1), ω k.val = (w k).val}) =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
        (⋃ w ∈ P, {ω | ∀ k : Fin (m + 1), ω k.val = some (w k)}) := by
  have hpwN : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → V | ∀ k : Fin (m + 1), ω k.val = (w k).val}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Subtype.ext ((h₁ k).symm.trans (h₂ k))
  have hpwW : (P : Set (Fin (m + 1) → S)).PairwiseDisjoint
      (fun w => {ω : ℕ → Option S | ∀ k : Fin (m + 1), ω k.val = some (w k)}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.2 fun ω h₁ h₂ => hne <| funext fun k =>
      Option.some.inj ((h₁ k).symm.trans (h₂ k))
  rw [measure_biUnion_finset hpwN (fun w _ =>
      measurableSet_setOf_forall_apply_eq m fun k => (w k).val),
    measure_biUnion_finset hpwW (fun w _ =>
      measurableSet_setOf_forall_apply_eq m fun k => some (w k))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw0 : w 0 = ⟨a, ha⟩ := hP0 w hw
  have hNcyl := Measure.markovChainLaw_dirac_setOf_forall_apply_eq N.randomWalk m
    (fun k => (w k).val)
  have hWcyl := Measure.markovChainLaw_dirac_setOf_forall_apply_eq (N.wired S).walk m
    (fun k => some (w k))
  simp only [hw0] at hNcyl hWcyl
  rw [hNcyl, hWcyl]
  exact Finset.prod_congr rfl fun i _ => (wired_walk_some_some hlf S _ _).symm

/-- Staying inside a finite set `S` forever without returning to `a ∈ S` has probability `0`. -/
private theorem markovChainLaw_stay_in_finset_zero [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (S : Finset V) {a : V} (ha : a ∈ S) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 = ⊤ ∧
          Function.hittingAfter ω {a} 1 = ⊤} = 0 := by
  classical
  have hconn : N.graph.Connected := ⟨hN⟩
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => trivial⟩
  let μN := markovChainLaw (Measure.dirac a) N.randomWalk
  let μW := markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (N.wired S).walk
  let BN (m : ℕ) : Set (ℕ → V) :=
    ⋃ w ∈ avoidPrefix S ha m, {ω | ∀ k : Fin (m + 1), ω k.val = (w k).val}
  let BW (m : ℕ) : Set (ℕ → Option S) :=
    ⋃ w ∈ avoidPrefix S ha m, {ω | ∀ k : Fin (m + 1), ω k.val = some (w k)}
  -- Pass from finite-horizon coupling to the decreasing intersection `⋂ m, BN m`.
  have hinter_eq : μN (⋂ m, BN m) = μW (⋂ m, BW m) :=
    tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun m => (MeasurableSet.biUnion
        (avoidPrefix S ha m).countable_toSet fun w _ =>
          measurableSet_setOf_forall_apply_eq m fun k => (w k).val).nullMeasurableSet)
        (antitone_avoidPrefix_iUnion S ha Subtype.val) ⟨0, measure_ne_top μN _⟩)
      ((tendsto_measure_iInter_atTop (fun m => (MeasurableSet.biUnion
        (avoidPrefix S ha m).countable_toSet fun w _ =>
          measurableSet_setOf_forall_apply_eq m fun k => some (w k)).nullMeasurableSet)
        (antitone_avoidPrefix_iUnion S ha some) ⟨0, measure_ne_top μW _⟩).congr fun m =>
          (markovChainLaw_stay_wired_level hlf S ha m (avoidPrefix S ha m)
            (fun w hw => (by simp only [avoidPrefix, Finset.mem_filter] at hw; exact hw.2.1 :
              w 0 = ⟨a, ha⟩))).symm)
  -- The wired walk on finite connected `N.wired S` is recurrent, so `μW (⋂ m, BW m) = 0`.
  have hW_zero : μW (⋂ m, BW m) = 0 := by
    have _ := (N.wired S).isIrreducible_walk (N.wired_connected hlf hconn S).preconnected
    have hrec : (N.wired S).walk.IsRecurrent (some ⟨a, ha⟩) :=
      ProbabilityTheory.Kernel.isRecurrent_of_finite (κ := (N.wired S).walk) (some ⟨a, ha⟩)
    have hret0 : μW {ω | Function.hittingAfter ω {some ⟨a, ha⟩} 1 = ⊤} = 0 := by
      simpa [ae_iff] using hrec.ae_hittingAfter_one_ne_top
    refine le_antisymm ((measure_mono fun ω hω => ?_).trans hret0.le) zero_le
    simp only [Set.mem_ofPred_eq, Function.hittingAfter_eq_top_iff]
    intro k hk
    have hm := Set.mem_iInter.1 hω k
    simp only [BW, avoidPrefix, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨w, ⟨_, hne⟩, hpre⟩ := hm
    exact fun hEq => hne ⟨k, Nat.lt_succ_self k⟩ hk
      (Option.some.inj ((hpre ⟨k, Nat.lt_succ_self k⟩).symm.trans hEq))
  refine le_antisymm ((measure_mono_ae ?_).trans (hinter_eq.trans hW_zero).le) zero_le
  filter_upwards [markovChainLaw_dirac_ae_apply_zero N.randomWalk a] with ω h0 hω
  refine Set.mem_iInter.2 fun m => ?_
  have hS : ∀ k : Fin (m + 1), ω k.val ∈ S := fun k =>
    Classical.not_not.1 (Function.hittingAfter_eq_top_iff.1 hω.1 k.val (Nat.zero_le _))
  simp only [BN, avoidPrefix, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun k => ⟨ω k.val, hS k⟩, ⟨Subtype.ext h0, fun k hk hEq => ?_⟩, fun _ => rfl⟩
  exact Function.hittingAfter_eq_top_iff.1 hω.2 k.val hk (congrArg Subtype.val hEq)

/-! ### The Green function formula -/

/-- For a finite set `S ∋ a` on a locally finite preconnected infinite network, the probability of
escaping `S` before returning to `a` is `(c(a) * R_S(a))⁻¹`. -/
private theorem markovChainLaw_escape_finset [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (S : Finset V) {a : V} (ha : a ∈ S) :
    markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.vertexWeight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  have hconn : N.graph.Connected := ⟨hN⟩
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => trivial⟩
  have hW := (N.wired S).escapeProb_eq (N.wired_connected hlf hconn S).preconnected
    (a := some ⟨a, ha⟩) (z := none) (Option.some_ne_none _)
  rw [escapeProb_def, measureReal_def, wired_weight_some hlf S ⟨a, ha⟩,
    ← N.wiredResistance_of_mem ha] at hW
  rw [markovChainLaw_escape_wired hlf S ha, ← ENNReal.ofReal_toReal (measure_ne_top _ _), hW,
    ENNReal.ofReal_inv_of_pos (mul_pos (vertexWeight_pos_of_preconnected hlf hN a)
      (by rw [N.wiredResistance_of_mem ha]
          exact (N.wired S).effResistance_pos
            (N.wired_connected hlf hconn S).preconnected (Option.some_ne_none _))),
    ENNReal.ofReal_mul (N.vertexWeight_nonneg a)]

/-- On a locally finite preconnected network on an infinite countable vertex type, the probability
of never returning to `a` is `(c(a) * R(a ↔ ∞))⁻¹` in `ℝ≥0∞`. -/
theorem markovChainLaw_hittingAfter_one_eq_top [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (a : V) :
    markovChainLaw (Measure.dirac a) N.randomWalk {ω | Function.hittingAfter ω {a} 1 = ⊤} =
      (ENNReal.ofReal (N.vertexWeight a) * N.resistanceToInfty a)⁻¹ := by
  classical
  have hconn : N.graph.Connected := ⟨hN⟩
  let μ := markovChainLaw (Measure.dirac a) N.randomWalk
  have _ : Nonempty V := ⟨a⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat V
  let S : ℕ → Finset V := fun n => insert a ((Finset.range n).image f)
  have hS_a : ∀ n, a ∈ S n := fun n => Finset.mem_insert_self a _
  have hS_mono : Monotone S := fun _ _ hmn =>
    Finset.insert_subset_insert a (Finset.image_subset_image (Finset.range_mono hmn))
  have hS_cov : ∀ x, ∃ n, x ∈ S n := fun x =>
    let ⟨k, hk⟩ := hf x
    ⟨k + 1, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), hk⟩)⟩
  let E (n : ℕ) : Set (ℕ → V) :=
    {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1}
  -- Continuity from above along `E n` gives `μ (⋂ n, E n) = (c(a) * R(a ↔ ∞))⁻¹`.
  have hinter : μ (⋂ n, E n) = (ENNReal.ofReal (N.vertexWeight a) * N.resistanceToInfty a)⁻¹ :=
    tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun n =>
        (TauCeti.Probability.measurableSet_hittingAfter_coord_lt
          (S n).measurableSet.compl (measurableSet_singleton a) 0 1).nullMeasurableSet)
        (fun _ _ hmn ω hω => lt_of_le_of_lt (Function.hittingAfter_set_antitone ω 0
          (Set.compl_subset_compl.2 (Finset.coe_subset.2 (hS_mono hmn)))) hω)
        ⟨0, measure_ne_top μ _⟩)
      ((ENNReal.Tendsto.const_mul (N.tendsto_wiredResistance hlf hconn a hS_mono hS_cov).2
        (Or.inr ENNReal.ofReal_ne_top)).inv.congr fun n =>
          (markovChainLaw_escape_finset hlf hN (S n) (hS_a n)).symm)
  -- The difference `{τ_a⁺ = ∞} \ ⋂ n, E n` is covered by the null events of staying in `S n`.
  have hdiff0 : μ ({ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n) = 0 := by
    have hcov : {ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n ⊆
        ⋃ n : ℕ, {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 = ⊤ ∧
          Function.hittingAfter ω {a} 1 = ⊤} := by
      rintro ω ⟨hret, hnot⟩
      obtain ⟨n, hn⟩ := not_forall.1 (by simpa [Set.mem_iInter] using hnot)
      exact Set.mem_iUnion.2 ⟨n, by_contra fun hne =>
        hn (lt_of_lt_of_eq (lt_top_iff_ne_top.2 hne) hret.symm), hret⟩
    exact le_antisymm ((measure_mono hcov).trans ((measure_iUnion_le _).trans
      (by simp [μ, markovChainLaw_stay_in_finset_zero hlf hN (S _) (hS_a _)]))) zero_le
  rw [← hinter]
  exact le_antisymm
    ((measure_mono (t := (⋂ n, E n) ∪ ({ω | Function.hittingAfter ω {a} 1 = ⊤} \ ⋂ n, E n))
        fun ω hω => if h : ω ∈ ⋂ n, E n then Or.inl h else Or.inr ⟨hω, h⟩).trans
      ((measure_union_le _ _).trans (by rw [hdiff0, add_zero])))
    (measure_mono (Function.iInter_hittingAfter_compl_lt_subset_eq_top
      (fun _ _ h => Finset.coe_subset.2 (hS_mono h))
      (fun x => let ⟨n, hn⟩ := hS_cov x; ⟨n, Finset.mem_coe.2 hn⟩) {a} 1))

/-- On a locally finite preconnected network on an infinite countable vertex type, the expected
number of visits to `a` starting at `a` is `c(a) * R(a ↔ ∞)` in `ℝ≥0∞`. -/
theorem tsum_pow_randomWalk_apply_singleton_self [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (a : V) :
    ∑' n, (N.randomWalk ^ n) a {a} =
      ENNReal.ofReal (N.vertexWeight a) * N.resistanceToInfty a := by
  have hmeas : MeasurableSet {ω : ℕ → V | Function.hittingAfter ω {a} 1 ≠ ⊤} :=
    TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1
  have hcompl : 1 - markovChainLaw (Measure.dirac a) N.randomWalk
        {ω | Function.hittingAfter ω {a} 1 ≠ ⊤} =
      markovChainLaw (Measure.dirac a) N.randomWalk {ω | Function.hittingAfter ω {a} 1 = ⊤} := by
    rw [← prob_compl_eq_one_sub hmeas]
    congr 1; ext ω; simp
  rw [ProbabilityTheory.Kernel.tsum_pow_apply_singleton_self, hcompl,
    markovChainLaw_hittingAfter_one_eq_top hlf hN a, inv_inv]

/-- **The Green function formula (Lyons–Peres, §2.1, Proposition 2.12 and Theorem 2.3)**: on a
locally finite preconnected network on an infinite countable vertex type, the expected number of
visits to `x` of the random walk started at `a` is `c(x) * R(a ↔ ∞) * P_x(τ_a < ∞)` in
`ℝ≥0∞`. -/
theorem tsum_pow_randomWalk_apply_singleton [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (a x : V) :
    ∑' n, (N.randomWalk ^ n) a {x} =
      ENNReal.ofReal (N.vertexWeight x) * N.resistanceToInfty a *
        markovChainLaw (Measure.dirac x) N.randomWalk
          {ω | Function.hittingAfter ω {a} 0 ≠ ⊤} := by
  have hca_pos : 0 < N.vertexWeight a :=
    vertexWeight_pos_of_preconnected hlf hN a
  have hca_ne0 : ENNReal.ofReal (N.vertexWeight a) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hca_pos
  have hcomp := ProbabilityTheory.Kernel.tsum_pow_comp_apply_singleton
    N.randomWalk (Measure.dirac x) a
  simp_rw [Measure.dirac_bind (Kernel.measurable _)] at hcomp
  rw [tsum_pow_randomWalk_apply_singleton_self hlf hN a] at hcomp
  have hbal : ENNReal.ofReal (N.vertexWeight a) * ∑' n, (N.randomWalk ^ n) a {x} =
      ENNReal.ofReal (N.vertexWeight x) * ∑' n, (N.randomWalk ^ n) x {a} := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => vertexWeight_mul_pow_randomWalk hlf n a x
  rw [hcomp] at hbal
  have hmul : ENNReal.ofReal (N.vertexWeight a) * ∑' n, (N.randomWalk ^ n) a {x} =
      ENNReal.ofReal (N.vertexWeight a) *
        (ENNReal.ofReal (N.vertexWeight x) * N.resistanceToInfty a *
          markovChainLaw (Measure.dirac x) N.randomWalk
            {ω | Function.hittingAfter ω {a} 0 ≠ ⊤}) := by
    rw [hbal]; ring
  exact (ENNReal.mul_right_inj hca_ne0 ENNReal.ofReal_ne_top).1 hmul

/-- On a locally finite preconnected network on an infinite countable vertex type, the random walk
is recurrent at `a` iff `N.resistanceToInfty a = ∞`. -/
theorem isRecurrent_randomWalk_iff_resistanceToInfty_eq_top [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (a : V) :
    N.randomWalk.IsRecurrent a ↔ N.resistanceToInfty a = ∞ := by
  have hca_ne0 : ENNReal.ofReal (N.vertexWeight a) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact vertexWeight_pos_of_preconnected hlf hN a
  rw [ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top,
    tsum_pow_randomWalk_apply_singleton_self hlf hN a, ENNReal.mul_eq_top]
  simp [hca_ne0, ENNReal.ofReal_ne_top]

/-- **Lyons–Peres Theorem 2.3**: on a locally finite preconnected network on an infinite countable
vertex type, the random walk is transient at `a` iff `N.resistanceToInfty a < ∞`. -/
theorem isTransient_randomWalk_iff_resistanceToInfty_lt_top [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (hN : N.graph.Preconnected) (a : V) :
    N.randomWalk.IsTransient a ↔ N.resistanceToInfty a < ∞ := by
  rw [ProbabilityTheory.Kernel.isTransient_iff,
    isRecurrent_randomWalk_iff_resistanceToInfty_eq_top hlf hN a, lt_top_iff_ne_top]

end TauCeti.ElectricalNetwork
