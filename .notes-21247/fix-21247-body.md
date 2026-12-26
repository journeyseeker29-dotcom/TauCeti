Roadmap: TransienceOfInfiniteNetworksAndTrees

Target: section 1.5 "The current to infinity" of [`TransienceOfInfiniteNetworksAndTrees/README.md`](https://github.com/TauCetiProject/TauCetiRoadmap/blob/6507a68d6be7b916a61939ab9a6d13d83be5e791/TauCetiRoadmap/TransienceOfInfiniteNetworksAndTrees/README.md), the target `exists_currentToInfty`: on a locally finite connected network on an infinite type with `R(a ↔ ∞) < ∞`, there is a unit flow `i` from `a` to infinity with `E(i) = R(a ↔ ∞)`; every unit flow `θ` with `E(θ) ≤ R(a ↔ ∞)` equals `i`; and along every exhaustion `S_n`, `c(x, y)(v_{S_n}(x) − v_{S_n}(y)) → i(x, y)` for all `x, y` (Lyons–Peres, Proposition 2.12).

The current to infinity is the unit flow of least energy from a vertex to infinity, and it is the limit of the currents of the wired networks. It builds on the voltages of the wired networks (#69083) and on the uniqueness of the minimal unit flow to infinity (#69547).

## Contents

* `TauCeti/Combinatorics/ElectricalNetwork/Infinite/Voltage.lean`: `wiredVoltage_mono`: wired voltages increase from `S` to `T ⊇ S`, if the vertices of `S` have conductance rows of finite support and the graph of `N.wired T` is preconnected; `tendsto_wiredVoltage`: on a locally finite preconnected network with infinitely many vertices and finite resistance from `a` to infinity, the wired voltages converge along every increasing exhaustion, to the supremum over all finite sets, so the limit does not depend on the exhaustion. `potentialEnergy_wiredVoltage`: the energy in `N` of the wired voltage is the wired resistance, if the vertices of `S` have conductance rows of finite support. `iSup_wiredVoltage_self`: the supremum of the wired voltages at the source `a`, which, under the hypotheses of `tendsto_wiredVoltage`, is the value at `a` of their limit, is the resistance from `a` to infinity.
* `TauCeti/Combinatorics/ElectricalNetwork/Infinite/Dirichlet.lean`: `lowerSemicontinuous_potentialEnergy`: the energy is a lower semicontinuous function of the potential, for the topology of pointwise convergence; `potentialEnergy_le_of_tendsto`: if potentials converge pointwise along a filter and frequently have energy at most `E`, the limit has energy at most `E`.
* `TauCeti/Combinatorics/ElectricalNetwork/Infinite/Current.lean`: `flowEnergyToInfty_cond_mul_sub`: the energy of the current driven by a potential is the energy of the potential; `isUnitFlowToInfty_iSup_wiredVoltage`: the supremum of the wired voltages drives a unit flow from `a` to infinity; `flowEnergyToInfty_iSup_wiredVoltage`: that flow has energy equal to the resistance from `a` to infinity, so the current to infinity is `i = c · dv` for the limit `v` of the wired voltages; `exists_currentToInfty`: the current to infinity, with its energy, its uniqueness and the convergence of the wired currents.

```lean
theorem TauCeti.ElectricalNetwork.wiredVoltage_mono {N : ElectricalNetwork V} {S T : Finset V}
    (hST : S ⊆ T) (hf : ∀ x ∈ S, (support (N.cond x)).Finite)
    (hT : (N.wired T).graph.Preconnected) (a x : V) :
    N.wiredVoltage S a x ≤ N.wiredVoltage T a x

theorem TauCeti.ElectricalNetwork.exists_currentToInfty [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    ∃ i, N.IsUnitFlowToInfty a i ∧ N.flowEnergyToInfty i = N.resistanceToInfty a ∧
      (∀ θ, N.IsUnitFlowToInfty a θ →
        N.flowEnergyToInfty θ ≤ N.resistanceToInfty a → θ = i) ∧
      ∀ {ι : Type*} [Preorder ι] {S : ι → Finset V},
        Monotone S → (∀ x, ∃ n, x ∈ S n) → ∀ x y,
        Tendsto (fun n => N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y)) atTop
          (𝓝 (i x y))
```

**Proof.** For `S ⊆ T`, the difference of the two voltages is a potential on the finite network `N.wired T` with value `0` at the merged vertex. By `finsum_cond_mul_wiredVoltage_sub` both voltages satisfy the same node law in `N` at the vertices of `S`, so the difference is harmonic there. By the maximum principle `exists_mem_le_of_harmonicAt` it is at most one of its values at the other vertices, where the voltage of `S` is `0` (`wiredVoltage_of_notMem_right`) and that of `T` is nonnegative (`wiredVoltage_nonneg`). The voltages are bounded by the wired resistances and so by the resistance to infinity, so they converge to their supremum. The wired voltage vanishes outside `S`, so `potentialEnergy_eq_wired` gives its energy as the Dirichlet energy of the voltage in `N.wired S`, the effective resistance by `dirichletEnergy_voltage`. Each term of the energy is continuous in the potential, so the sum is lower semicontinuous by `lowerSemicontinuous_tsum`. At each vertex the node law of the wired voltages is a finite sum, so it passes to the limit, which therefore drives a unit flow. The energy of each wired voltage is a wired resistance, so by `potentialEnergy_le_of_tendsto` the energy of the limit is at most the resistance to infinity. Thomson's bound `resistanceToInfty_le_flowEnergyToInfty` gives the other inequality, and `IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le` gives uniqueness.

## Deviations

* The roadmap states the convergence for sequences of finite sets; here the exhaustion is indexed by any preorder.
* The roadmap bounds the energy of the limit by finite partial sums; here it follows from the lower semicontinuity of the energy (`potentialEnergy_le_of_tendsto`).
* `tendsto_wiredVoltage`, `isUnitFlowToInfty_iSup_wiredVoltage`, `flowEnergyToInfty_iSup_wiredVoltage` and `exists_currentToInfty` take `hlf : N.IsLocallyFiniteNetwork` as their first explicit argument and stay in `TauCeti.ElectricalNetwork`, as the neighbouring theorems `resistanceToInfty_le_flowEnergyToInfty` and `IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le` of the foundations do.

## Attribution

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016, Section 2.5 and Proposition 2.12.
* The monotonicity of the wired voltages follows the route written in the roadmap, section 1.5.

## Checks

A full build of this commit passed.

Q1 Mathlib duplicates: checked — Mathlib has no electrical networks and no flows to infinity. `tendsto_atTop_ciSup` and `tendsto_atTop_finset_of_monotone` are used for the limit, and `lowerSemicontinuous_tsum` for the semicontinuity of the energy.
Q2 Tau Ceti duplicates: checked — `monotone_wiredResistance` and `tendsto_wiredResistance` are the statements for the resistance, the value of the voltage at `a`, and come from a variational principle that does not give the other vertices. `isUnitFlow_current` and `isLeast_flowEnergy` are the statements between two vertices of a finite network; `flowEnergy_current` is the finite form of the energy identity. Titles of open and closed PRs were searched for "voltage", "wired", "current infinity", "unit flow" and "electrical network": none has these statements.
Q3 Hypotheses: checked — `lowerSemicontinuous_potentialEnergy` and `flowEnergyToInfty_cond_mul_sub` have no hypotheses. In the examples all other hypotheses hold, unlisted conductances are `0`, and `P` is the network of two vertices `a`, `b` with conductance `1`; `Q` has conductance `1` between `a` and every natural number and between `0` and a further vertex `e`.
- `wiredVoltage_mono`: `hST` kept — `P`, `S = {a}`, `T = ∅`, `x = a`: `1 ≤ 0` fails; `hf` kept — conductance `1` between `a` and `b`, `a` and `d`, `b` and every natural number, `0` and `e`; `S = {a, b}`, `T = {a, b, 0}`, `x = a`: the edges from `b` to the merged vertex have the junk conductance `0`, so the voltages are `1` and `3 / 4`; `hT` kept — `P`, `S = {a}`, `T = {a, b}`, `x = a`: `1 ≤ 0` fails.
- `tendsto_wiredVoltage`, always at `x = a`: `[Infinite V]` kept — `P` with `S 0 = {a}` and `S n = {a, b}` for `n ≥ 1`: the limit is `0` and the supremum `1`; `hlf` kept — `Q`, `S n = {a, e, 0, …, n}`: the merged vertex is isolated in `N.wired (S n)`, so the limit is `0`, while `{a, 0}` gives the supremum `2`, which is also the resistance to infinity; `hconn` kept — `P` together with infinitely many isolated vertices, `S n` an increasing exhaustion with `a` and `b` in every `S n`: the limit is `0` and the supremum `1`; `hR` kept — ℤ with unit conductances, `a = 0`, `S n = {-n, …, n}`: the voltages at `0` are `(n + 1) / 2`; `hS` kept — the half-line with conductance `2 ^ k` between `k` and `k + 1`, `a = 0`, `S n = ∅` for odd `n` and `{0, …, n}` for even `n`: infinitely many values are `0` and the supremum is `2`; `hcover` kept — the same half-line with `S n = {0}`: the values are `1`. `[Preorder ι]` is needed to state it.
- `potentialEnergy_wiredVoltage`: `hf` kept — `Q`, `S = {a, 0}`: the infinite sum of conductances from `a` to the outside of `S` has the junk value `0` in `N.wired S`, so the wired resistance is `2` and the voltage is `2` at `a`, `1` at `0` and `0` elsewhere; its energy is `∞`, since every `n ≥ 1` contributes `4`.
- `potentialEnergy_le_of_tendsto`, on two vertices with conductance `1`, with `g` equal to `1` at one vertex and `0` at the other, energy `1`, `E = 0`, and `l = atTop` on `ℕ`: `hfg` kept — `f i = 0` for all `i`, of energy `0`, and `g` has energy `1 > E`; `hE` kept — `f i = g` for all `i`, which converges to `g`.
- `iSup_wiredVoltage_self` has no hypotheses: if the resistance to infinity is infinite, the wired resistances are unbounded, so both sides are the junk value `0`.
- `flowEnergyToInfty_iSup_wiredVoltage`: `[Infinite V]` kept — the path `b – a – d` with unit conductances on three vertices: the wired voltage of `{a, b}` is `1` at `a` and `b`, that of `{a, d}` is `1` at `a` and `d`, so all suprema are `1`: `energy = 0`, `resistance = 1`; `hlf` kept — `Q` with one more vertex `e'` and conductance `1` between `1` and `e'`: the edges from `a` to the merged vertex have the junk conductance `0`, the wired voltages of `{a, 0, 1, e', 2, …, n}` are `1` at `0` and `2` at `a`, `1`, `e'`, `2`, …, `n`, those of `{a, 1, 0, e, 2, …, n}` are `2` at `0` and `e`, so all suprema are `2`: `energy = 0`, `resistance = 2`; `hconn` kept — the same path `b – a – d` together with infinitely many isolated vertices: a wired network that contains an isolated vertex is not connected and has voltage `0`, so again all suprema are at most `1`, equal to `1` at `a`, `b` and `d`, the energy is `0` and the resistance is `1`; `hR` kept — ℤ with unit conductances: the voltages are unbounded, so every supremum is the junk value `0` and the energy is `0`, while the resistance is `∞`.
- `isUnitFlowToInfty_iSup_wiredVoltage`: `[Infinite V]` kept — `P`: the resistance = `1`, and there is no unit flow to infinity on a finite type; `hlf` kept — `Q`: the resistance is `2`, the suprema of the voltages are `1` at `0` and `0` at `e`, so the net outflow at `e` is `-1`; `hconn` kept — `P` with infinitely many isolated vertices: the resistance is `1`, the suprema are `1` at `a` and `0` at `b`, so the net outflow at `b` is `-1`; `hR` kept — ℤ with unit conductances: the voltages are unbounded, so every supremum is the junk value `0` and the flow is `0`.
- `exists_currentToInfty`: `[Infinite V]` kept — `P`, as before; `hlf` kept — `Q` with the exhaustion `{a, e, 0, …, n}`: the merged vertex is isolated, so the wired currents are `0`, and `0` is not a unit flow; `hconn` kept — `P` with infinitely many isolated vertices: a unit flow would have net outflow `-1` at `b`; `hR` kept — ℤ with unit conductances and `a = 0`: one unit of flow can go to the right or to the left, both with energy at most `∞`, so no flow is the only one. `[Preorder ι]` is needed to state it, as for `tendsto_wiredVoltage`.
Q4 Section variables: checked — `{V : Type*}` and `N` are used by every statement; `N` is implicit where a hypothesis determines it. The theorems on the current bind `N` as an implicit variable, like the other theorems on `IsUnitFlowToInfty`.
Q5 Proofs of at most 50 lines: checked — every proof is under 50 lines.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

<!--tauceti-target:v1 {"focus":"TransienceOfInfiniteNetworksAndTrees","id":"current-to-infinity"}-->
