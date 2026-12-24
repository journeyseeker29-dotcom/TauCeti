/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic

/-! Foundation stub. -/

set_option warningAsError false

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K L : V → V → ℂ}
  {C_K C_L : ℝ≥0} {δ δ' A A' r : ℝ} {Φ ψ θ η g : 𝓢(V, ℂ)} {b : ℤ → V → ℂ} {x₀ : V}

/-- **The adjoint of a paraproduct annihilates `1`.** Let `Φ` and `θ` have topological support in
`ball 0 1`, let `∫ θ = 0`, let `‖b j‖ ≤ A'` almost everywhere for all `j`, and write
`h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`. Let the bilinear form `P` be
`P f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`, with convergent sums, and let it have the off-diagonal
kernel `L`, a standard kernel. Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact
support and be `1` on `ball x₀ (2 * r)`. Then the pairing of `P* 1` with `g` is zero. -/
theorem HasOffDiagKernel.pairingOne_flip_eq_zero_of_hasSum (hPL : HasOffDiagKernel P L volume)
    (hL : IsStandardKernel L (finrank ℝ V) C_L δ') (hΦs : tsupport Φ ⊆ ball 0 1)
    (hθs : tsupport θ ⊆ ball 0 1) (hθ : ∫ x, θ x = 0) (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A')
    (hP : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x) (P f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne P.flip (fun u v ↦ L v u) volume x₀ η g = 0 := by
  sorry

/-- **The paraproduct of `T1` has the same `T1`.** Write `h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`.
Let `Φ`, `ψ`, `θ` have topological support in `ball 0 1`, let `∫ Φ = 1`, and let
`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)` for `c ≠ 0`, where `h_c x = |c ^ dim V| h (c x)`. Let the
bilinear form `B` be continuous in the second variable and have the off-diagonal kernel `K`, a
standard kernel, and let `‖⟨T1, g⟩‖ ≤ A r ^ (dim V / 2) ‖g‖₂` for all `g` of integral zero with
topological support in a ball of radius `r`. Let `b_j x`, at most `A'` in norm for almost all `x`,
be the pairing of `T1` with `ψ_j (· - x)`. Let the bilinear form `P` be
`P f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`, with convergent sums, and let it have the off-diagonal
kernel `L`, a standard kernel.

Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact support and be `1` on
`ball x₀ (2 * r)`. Then the pairings of `P 1` and of `T1` with `g` are equal. -/
theorem HasOffDiagKernel.pairingOne_eq_pairingOne_of_hasSum (hPL : HasOffDiagKernel P L volume)
    (hL : IsStandardKernel L (finrank ℝ V) C_L δ') (hBc : ∀ f, Continuous (B f))
    (hBK : HasOffDiagKernel B K volume) (hK : IsStandardKernel K (finrank ℝ V) C_K δ)
    (hT : ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η →
      (∀ y ∈ ball x (2 * r), η y = 1) → tsupport g ⊆ ball x r → ∫ y, g y = 0 →
      ‖pairingOne B K volume x η g‖ ≤ A * √r ^ finrank ℝ V * (eLpNorm g 2).toReal)
    (hΦs : tsupport Φ ⊆ ball 0 1) (hψs : tsupport ψ ⊆ ball 0 1) (hθs : tsupport θ ⊆ ball 0 1)
    (hΦ : ∫ x, Φ x = 1)
    (hrep : ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(V, ℂ)),
      convolution (lsmul ℂ ℂ)
          (|(2 * c) ^ finrank ℝ V| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • ψ.dilate hc) f))
    (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A')
    (hbT : ∀ (j : ℤ) (x x₀ : V) (r : ℝ) (η : 𝓢(V, ℂ)), HasCompactSupport η →
      (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆ ball x₀ r →
      b j x = pairingOne B K volume x₀ η ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x))
    (hP : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x) (P f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne P L volume x₀ η g = pairingOne B K volume x₀ η g := by
  sorry

end TauCeti
