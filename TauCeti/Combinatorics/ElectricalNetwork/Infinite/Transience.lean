/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence

/-!
# STAND-IN, never in a PR

The statement of the piece `never-return` with `sorry`, in the module where that piece puts it.
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Infinite V]
  {N : ElectricalNetwork V}

/-- STAND-IN with `sorry`: transience at `a` is finiteness of the resistance to infinity. -/
theorem isTransient_walk_iff_resistanceToInfty_lt_top (hlf : N.IsLocallyFiniteNetwork)
    (hN : N.graph.Preconnected) (a : V) :
    N.walk.IsTransient a ↔ N.resistanceToInfty a < ∞ := by
  sorry

end TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork
