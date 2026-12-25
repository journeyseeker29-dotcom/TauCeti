/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Gradient

/-!
# The gradient of a Lipschitz function

## Main results

* `TauCeti.norm_gradient_le_of_lipschitz`: the gradient of a `C`-Lipschitz scalar function has norm
  at most `C`, the version of `norm_fderiv_le_of_lipschitz` for `gradient`.
-/

public section

open scoped Gradient NNReal

namespace TauCeti

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The gradient of a `C`-Lipschitz function has norm at most `C` at every point. No
differentiability is assumed: where the function is not differentiable, its gradient is `0`. -/
theorem norm_gradient_le_of_lipschitz {f : F → 𝕜} {C : ℝ≥0} (hf : LipschitzWith C f) (x : F) :
    ‖∇ f x‖ ≤ C :=
  (norm_gradient_eq_norm_fderiv f x).trans_le (norm_fderiv_le_of_lipschitz 𝕜 hf)

end TauCeti
