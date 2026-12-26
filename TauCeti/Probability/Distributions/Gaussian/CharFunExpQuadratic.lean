/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Analytic
import TauCeti.Probability.Distributions.Gaussian.Decomposition

/-!
# Characteristic functions which are the exponential of a quadratic polynomial near the origin

A probability measure on `ℝ` whose characteristic function agrees near `0` with `exp ∘ Q`, for a
complex polynomial `Q` of degree at most two, is normal. The equality is assumed only near `0` and
no moment is assumed; a point mass counts as normal, as in Mathlib. This turns functional equations
for logarithms of characteristic functions, whose solutions are polynomials of degree at most two,
into characterizations of the normal law, such as the Kac–Bernstein theorem.

Since `exp ∘ Q` is entire, `z ↦ exp (Q (-i z))` is the complex moment-generating function of the
measure on all of `ℂ` (`TauCeti.eq_integral_cexp_of_charFun_eventuallyEq`), and a complex
moment-generating function of this form is that of a normal law
(`TauCeti.hasGaussianLaw_of_complexMGF_eq_cexp_eval`).

## Main results

* `TauCeti.isGaussian_of_charFun_eventuallyEq_cexp_eval_of_natDegree_le_two`: the criterion.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz), Thm 2.3.5 and Cor 2.3.6, p. 28, for the extension from a
  neighbourhood of `0`.
-/

public section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory
open scoped Topology

namespace TauCeti

/-- If the characteristic function of a probability measure `μ` on `ℝ` agrees near `0` with
`exp ∘ Q` for a complex polynomial `Q` of degree at most two, then `μ` is normal. The variance may
be zero, and no moment is assumed. -/
theorem isGaussian_of_charFun_eventuallyEq_cexp_eval_of_natDegree_le_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {Q : ℂ[X]} (hQ : Q.natDegree ≤ 2)
    (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (Q.eval (t : ℂ))) : IsGaussian μ := by
  -- The complex moment-generating function is `z ↦ exp (Q (-i z))` on all of `ℂ`.
  have hmgf (z : ℂ) : complexMGF id μ z = cexp ((Q.comp (C (-I) * X)).eval z) := by
    have hd : DifferentiableOn ℂ (fun w ↦ cexp (Q.eval w)) (Metric.ball 0 (‖z‖ + 1)) :=
      Q.differentiable.cexp.differentiableOn
    have hz := eq_integral_cexp_of_charFun_eventuallyEq h hd (z := -I * z) (by simp)
    simp only [eval_comp, eval_mul, eval_C, eval_X, hz, complexMGF, id, ← mul_assoc, mul_neg,
      I_mul_I, neg_neg, one_mul]
  have hdeg : (Q.comp (C (-I) * X)).natDegree ≤ 2 := by
    rwa [natDegree_comp, natDegree_C_mul_X _ (neg_ne_zero.2 I_ne_zero), mul_one]
  have := (hasGaussianLaw_of_complexMGF_eq_cexp_eval hdeg hmgf).isGaussian_map
  rwa [Measure.map_id] at this

end TauCeti
