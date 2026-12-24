/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Dirichlet

/-!
# Voltages of wired networks

For a finite set `S` of vertices of an electrical network `N`, possibly infinite, the wired voltage
`N.wiredVoltage S a` is the voltage of the unit current from `a` to the merged vertex of
`N.wired S`, as a potential on all vertices of `N`: it is `0` outside `S`.

## Main definitions

* `TauCeti.ElectricalNetwork.wiredVoltage`: the wired voltage, `0` when `a ∉ S`.

## Main results

* `TauCeti.ElectricalNetwork.finsum_cond_mul_wiredVoltage_sub`: if the graph of `N.wired S` is
  preconnected, the wired voltage drives in `N` a current that leaves `a` with total `1` and has no
  net outflow at the other vertices of `S`, at each vertex whose conductance row has finite support.
* `TauCeti.ElectricalNetwork.wiredVoltage_mono`: wired voltages increase from `S` to
  `T ⊇ S`, if the vertices of `S` have conductance rows of finite support and the graph of
  `N.wired T` is preconnected.
* `TauCeti.ElectricalNetwork.tendsto_wiredVoltage`: on a locally finite preconnected network with
  infinitely many vertices and finite resistance from `a` to infinity, the wired voltages converge
  along every increasing exhaustion, to a limit that does not depend on the exhaustion.
* `TauCeti.ElectricalNetwork.potentialEnergy_wiredVoltage`: the energy in `N` of the wired voltage
  is the wired resistance, if the vertices of `S` have conductance rows of finite support.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The wired voltage of a finite set `S`: the voltage at `x` of the unit current from `a` to the
merged vertex `none` in `N.wired S`, where vertices outside `S` stand for `none`. So it is `0` when
`x ∉ S` and when `a ∉ S`. It is also `0` when `N.wired S` is disconnected, the junk value of
`TauCeti.ElectricalNetwork.voltage`. -/
noncomputable def wiredVoltage (S : Finset V) (a x : V) : ℝ := by
  classical
  exact (N.wired S).voltage (if h : a ∈ S then some ⟨a, h⟩ else none) none
    (if h : x ∈ S then some ⟨x, h⟩ else none)

/-- The wired voltage is a voltage in `N.wired S`. -/
theorem wiredVoltage_def [DecidableEq V] (S : Finset V) (a x : V) :
    N.wiredVoltage S a x = (N.wired S).voltage (if h : a ∈ S then some ⟨a, h⟩ else none) none
      (if h : x ∈ S then some ⟨x, h⟩ else none) := by
  rw [wiredVoltage]
  -- `wiredVoltage` uses `Classical.decEq V`; `congr!` matches the caller's instance.
  congr!

variable {N} in
/-- **The node law of the wired voltage.** If the graph of `N.wired S` is preconnected, then at
every vertex `x ∈ S` whose conductance row has finite support the current driven by the wired
voltage in `N` has net outflow `1` if `x = a`, and `0` otherwise. -/
theorem finsum_cond_mul_wiredVoltage_sub [DecidableEq V] {S : Finset V}
    (hS : (N.wired S).graph.Preconnected) (a : V) {x : V} (hx : x ∈ S)
    (hf : (support (N.cond x)).Finite) :
    ∑ᶠ y, N.cond x y * (N.wiredVoltage S a x - N.wiredVoltage S a y) = if x = a then 1 else 0 := by
  rw [← N.laplacian_wired_mulVec_some (f := N.wiredVoltage S a) (g := (N.wired S).voltage
    (if h : a ∈ S then some ⟨a, h⟩ else none) none) (fun y => by simp [wiredVoltage_def])
    (fun y hy => by simp [wiredVoltage_def, hy]) ⟨x, hx⟩ hf,
    laplacian_mulVec_voltage_apply _ hS (Option.some_ne_none _)]
  by_cases ha : a ∈ S
  · simp [ha]
  · simp [ha, ne_of_mem_of_not_mem hx ha]

/-- The wired voltage lies between `0` and the wired resistance. -/
theorem wiredVoltage_mem_Icc (S : Finset V) (a x : V) :
    N.wiredVoltage S a x ∈ Set.Icc 0 (N.wiredResistance S a) := by
  classical
  by_cases ha : a ∈ S
  · rw [wiredVoltage_def, dite_eq_left ha, wiredResistance_of_mem _ ha]
    exact ⟨voltage_nonneg _ _ _ _, voltage_le_effResistance _ _ _ _⟩
  · simp [wiredVoltage_def, ha]

variable {N}

/-- If every vertex of `S` has a conductance row of finite support, the energy in `N` of the wired
voltage is the wired resistance. -/
theorem potentialEnergy_wiredVoltage {S : Finset V} (hf : ∀ x : S, (support (N.cond x)).Finite)
    (a : V) :
    N.potentialEnergy (N.wiredVoltage S a) = ENNReal.ofReal (N.wiredResistance S a) := by
  classical
  rw [potentialEnergy_eq_wired hf
    (g := (N.wired S).voltage (if h : a ∈ S then some ⟨a, h⟩ else none) none)
    (fun x hx => by_contra fun h => hx (by simp [wiredVoltage_def, mt Finset.mem_coe.2 h]))
    (fun x => by simp [wiredVoltage_def]) (voltage_apply_right _ _ _), dirichletEnergy_voltage]
  by_cases ha : a ∈ S
  · rw [dite_eq_left ha, wiredResistance_of_mem _ ha]
  · simp [ha]

/-- **Wired voltages increase with the finite set**: for `S ⊆ T`, the wired voltage of `S` is at
most that of `T` if every vertex of `S` has a conductance row of finite support and the graph of
`N.wired T` is preconnected. -/
theorem wiredVoltage_mono {S T : Finset V} (hST : S ⊆ T) (hf : ∀ x ∈ S, (support (N.cond x)).Finite)
    (hT : (N.wired T).graph.Preconnected) (a x : V) :
    N.wiredVoltage S a x ≤ N.wiredVoltage T a x := by
  classical
  by_cases hx : x ∈ S
  swap
  · simpa [wiredVoltage_def _ S, hx] using (N.wiredVoltage_mem_Icc T a x).1
  by_cases hS : (N.wired S).graph.Connected
  swap
  · simpa [wiredVoltage_def _ S, voltage_eq_zero_of_not_connected _ hS] using
      (N.wiredVoltage_mem_Icc T a x).1
  -- The difference of the voltages is a potential on `N.wired T`, harmonic at the vertices of `S`.
  let u (y : V) : ℝ := N.wiredVoltage S a y - N.wiredVoltage T a y
  let g (o : Option T) : ℝ := o.elim 0 fun y => u y
  have hharm (o : Option T) (ho : o ∉ {o : Option T | ∀ y ∈ o, (y : V) ∉ S}) :
      (N.wired T).HarmonicAt g o := by
    obtain ⟨y, rfl, hy⟩ : ∃ y, o = some y ∧ (y : V) ∈ S := by simpa using ho
    have hu (z : V) : N.cond y z * (u y - u z) =
        N.cond y z * (N.wiredVoltage S a y - N.wiredVoltage S a z) -
          N.cond y z * (N.wiredVoltage T a y - N.wiredVoltage T a z) := by ring
    rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero, N.laplacian_wired_mulVec_some (f := u)
      (fun _ => rfl) (fun z hz => by simp [g, u, wiredVoltage_def, hz, mt (@hST z) hz]) y (hf y hy)]
    simp_rw [hu]
    rw [finsum_sub_distrib ((hf y hy).subset fun z hz => left_ne_zero_of_mul hz)
      ((hf y hy).subset fun z hz => left_ne_zero_of_mul hz),
      finsum_cond_mul_wiredVoltage_sub hS.preconnected a hy (hf y hy),
      finsum_cond_mul_wiredVoltage_sub hT a y.property (hf y hy), sub_self]
  -- By the maximum principle it is at most one of its values outside `S`, which are nonpositive.
  obtain ⟨o, ho, -, hle⟩ := (N.wired T).exists_mem_le_of_harmonicAt (some ⟨x, hST hx⟩)
    ⟨none, by simp, hT _ _⟩ fun o _ => hharm o
  refine sub_nonpos.1 (hle.trans ?_)
  rcases o with _ | y
  · exact le_rfl
  · have hy : (y : V) ∉ S := ho y rfl
    simpa [g, u, wiredVoltage_def _ S, hy] using (N.wiredVoltage_mem_Icc T a y).1

/-- **Convergence of the wired voltages.** On a locally finite preconnected network with infinitely
many vertices and finite resistance from `a` to infinity, the wired voltages converge at every
vertex along every increasing exhaustion by finite sets. The limit is the supremum of the wired
voltages over all finite sets, so it does not depend on the exhaustion. -/
theorem tendsto_wiredVoltage [Infinite V] (hlf : N.IsLocallyFiniteNetwork)
    (hconn : N.graph.Preconnected) {a : V} (hR : N.resistanceToInfty a ≠ ∞) {ι : Type*} [Preorder ι]
    {S : ι → Finset V} (hS : Monotone S) (hcover : ∀ x, ∃ i, x ∈ S i) (x : V) :
    Tendsto (fun i => N.wiredVoltage (S i) a x) atTop
      (𝓝 (⨆ T : Finset V, N.wiredVoltage T a x)) := by
  have hrow := N.isLocallyFiniteNetwork_def.1 hlf
  refine (tendsto_atTop_ciSup (fun S T hST => wiredVoltage_mono hST (fun y _ => hrow y)
    (connected_wired hconn (fun y => hrow y) T.exists_notMem).preconnected a x) ?_).comp
    (tendsto_atTop_finset_of_monotone hS hcover)
  refine ⟨(N.resistanceToInfty a).toReal, ?_⟩
  rintro _ ⟨T, rfl⟩
  exact (N.wiredVoltage_mem_Icc T a x).2.trans ((ENNReal.ofReal_le_iff_le_toReal hR).1
    (N.ofReal_wiredResistance_le_resistanceToInfty T a))

end TauCeti.ElectricalNetwork
