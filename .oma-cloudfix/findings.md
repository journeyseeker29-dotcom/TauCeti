# Blocking review findings on PR #61602 (head 31a8114740a)

### 🟡 api-design — request_changes  `claude/claude-opus-5-5`

`SimpleGraph.unitNetwork` and its characteristic API sit in the `Kirchhoff.lean` leaf, but the LaplacianSpectraAndSpanningTrees roadmap needs them, so that work would have to import the eigenvalue and Moore–Penrose stack just to get the network. The normal-form lemma `L⁺ 𝟙 = 0` is also missing `@[simp]`.

- `TauCeti/Combinatorics/ElectricalNetwork/Kirchhoff.lean:118` — `SimpleGraph.unitNetwork`, `unitNetwork_cond`, `graph_unitNetwork`, `weight_unitNetwork` and `laplacian_unitNetwork` are general network infrastructure, but they live in the Kirchhoff leaf file, which publicly imports `MoorePenrose` and `LapMatrix.Eigenvalues`. Downstream consumers of `unitNetwork` must pull in that unrelated stack. _Fix:_ Move `unitNetwork`, `unitNetwork_cond`, `graph_unitNetwork` and `weight_unitNetwork` to `ElectricalNetwork/Basic.lean`, or to a new `ElectricalNetwork/UnitNetwork.lean`. Move `laplacian_unitNetwork` to `EffectiveResistance.lean`, which already imports `WeightedGraph.Laplacian.Basic` (home of `laplacian_adjMatrix`). Leave only the pseudoinverse and Kirchhoff results in this file.
- `TauCeti/Combinatorics/ElectricalNetwork/Kirchhoff.lean:64` — `moorePenroseInverse_laplacian_mulVec_one` (`L⁺ *ᵥ 1 = 0`) is a normal-form rewrite but is not tagged `@[simp]`, unlike its counterpart `laplacian_mulVec_one`. _Fix:_ Add `@[simp]` to `moorePenroseInverse_laplacian_mulVec_one`.


### 🟡 placement — request_changes  `claude/claude-opus-5-5`

The general unit-conductance network `SimpleGraph.unitNetwork` and its basic API are defined in the Kirchhoff file, even though they rely on no spectral or pseudoinverse theory; they should move to the earlier ElectricalNetwork files that define `cond`/`graph`/`weight` and `laplacian`. All imports are used.

- `TauCeti/Combinatorics/ElectricalNetwork/Kirchhoff.lean:118` — `SimpleGraph.unitNetwork`, `unitNetwork_cond`, `graph_unitNetwork` and `weight_unitNetwork` define and describe the general unit network of a simple graph, but they live in the Kirchhoff file. They only use `ElectricalNetwork`, `graph`, `graph_adj`, `weight` and `weight_def`, all from `Basic.lean`, so downstream users would have to import the Moore–Penrose and eigenvalue theory to get this network. _Fix:_ Move `unitNetwork`, `unitNetwork_cond`, `graph_unitNetwork` and `weight_unitNetwork` into `TauCeti/Combinatorics/ElectricalNetwork/Basic.lean`, next to `graph` and `weight`. Kirchhoff.lean should then use them rather than define them.
- `TauCeti/Combinatorics/ElectricalNetwork/Kirchhoff.lean:147` — `laplacian_unitNetwork` is a basic Laplacian identity for the unit network, but it sits in the Kirchhoff leaf file. It depends only on `laplacian_def`, `of` and `SimpleGraph.laplacian_adjMatrix`, all of which `EffectiveResistance.lean` already has. _Fix:_ Move `laplacian_unitNetwork` into `TauCeti/Combinatorics/ElectricalNetwork/EffectiveResistance.lean`, next to `laplacian_def`.
