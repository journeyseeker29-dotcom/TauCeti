/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom

/-!
# The atomic Hardy space `H¹_q(X)`

For a pseudometric measure space `(X, d, μ)`, a real Banach space `E`, and an exponent
`1 ≤ q ≤ ∞`, the **atomic Hardy space** `TauCeti.AtomicHardySpace E q μ` is the additive subgroup
of almost-everywhere equivalence classes `f : X →ₘ[μ] E` satisfying `TauCeti.MemAtomicHardy`.

This file sets up the subgroup, its coercion to functions, and the basic compatibility of
`MemAtomicHardy.toAtomicHardy` with the group operations.

## Main declarations

* `TauCeti.AtomicHardySpace`: the atomic Hardy space `H¹_q(X)` as an `AddSubgroup (X →ₘ[μ] E)`.
* `TauCeti.MemAtomicHardy.toAtomicHardy`: the class in `AtomicHardySpace E q μ` of a function
  satisfying `MemAtomicHardy f q μ`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} {μ : Measure X}

variable (E q μ) in
/-- The **atomic Hardy space** `H¹_q(X)`: the additive subgroup of almost-everywhere classes
`f : X →ₘ[μ] E` with finite atomic `(1, q)`-norm. -/
def AtomicHardySpace : AddSubgroup (X →ₘ[μ] E) where
  carrier := {f | MemAtomicHardy f q μ}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact MemAtomicHardy.zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq]
    exact (MemAtomicHardy.add hf hg).congr_ae (AEEqFun.coeFn_add f g).symm
  neg_mem' {f} hf := by
    rw [Set.mem_ofPred_eq]
    exact hf.neg.congr_ae (AEEqFun.coeFn_neg f).symm

/-- The element of `AtomicHardySpace E q μ` represented by a function in `MemAtomicHardy`. -/
def MemAtomicHardy.toAtomicHardy (f : X → E) (hf : MemAtomicHardy f q μ) :
    AtomicHardySpace E q μ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, hf.congr_ae (AEEqFun.coeFn_mk _ _).symm⟩

theorem MemAtomicHardy.coeFn_toAtomicHardy {f : X → E} (hf : MemAtomicHardy f q μ) :
    (hf.toAtomicHardy f : X →ₘ[μ] E) =ᵐ[μ] f :=
  AEEqFun.coeFn_mk _ _

namespace AtomicHardySpace

instance instCoeFun : CoeFun (AtomicHardySpace E q μ) (fun _ ↦ X → E) :=
  ⟨fun f ↦ ((f : X →ₘ[μ] E) : X → E)⟩

@[ext high]
theorem ext {f g : AtomicHardySpace E q μ} (h : f =ᵐ[μ] g) : f = g := by
  ext
  exact h

theorem mem_atomicHardySpace_iff {f : X →ₘ[μ] E} :
    f ∈ AtomicHardySpace E q μ ↔ MemAtomicHardy f q μ :=
  Iff.rfl

protected theorem memAtomicHardy (f : AtomicHardySpace E q μ) : MemAtomicHardy f q μ :=
  f.prop

theorem eAtomicNorm_lt_top (f : AtomicHardySpace E q μ) : eAtomicNorm f q μ < ∞ :=
  (AtomicHardySpace.memAtomicHardy f).eAtomicNorm_lt_top

theorem eAtomicNorm_ne_top (f : AtomicHardySpace E q μ) : eAtomicNorm f q μ ≠ ∞ :=
  (AtomicHardySpace.memAtomicHardy f).eAtomicNorm_ne_top

@[fun_prop]
protected theorem stronglyMeasurable (f : AtomicHardySpace E q μ) : StronglyMeasurable f :=
  f.val.stronglyMeasurable

@[fun_prop]
protected theorem aestronglyMeasurable (f : AtomicHardySpace E q μ) :
    AEStronglyMeasurable f μ :=
  f.val.aestronglyMeasurable

@[simp]
theorem toAtomicHardy_coeFn (f : AtomicHardySpace E q μ) (hf : MemAtomicHardy f q μ) :
    hf.toAtomicHardy f = f :=
  ext hf.coeFn_toAtomicHardy

variable (E q μ) in
theorem coeFn_zero : ⇑(0 : AtomicHardySpace E q μ) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_neg (f : AtomicHardySpace E q μ) : ⇑(-f) =ᵐ[μ] -f :=
  AEEqFun.coeFn_neg _

theorem coeFn_add (f g : AtomicHardySpace E q μ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : AtomicHardySpace E q μ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_eq_toAtomicHardy_iff
    {f g : X → E} {hf : MemAtomicHardy f q μ} {hg : MemAtomicHardy g q μ} :
    hf.toAtomicHardy f = hg.toAtomicHardy g ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ hf.coeFn_toAtomicHardy.symm.trans (by rw [h]; exact hg.coeFn_toAtomicHardy),
    fun h ↦ ext (hf.coeFn_toAtomicHardy.trans (h.trans hg.coeFn_toAtomicHardy.symm))⟩

@[simp]
theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_zero :
    (MemAtomicHardy.zero (X := X) (E := E) (q := q) (μ := μ)).toAtomicHardy 0 = 0 :=
  ext (MemAtomicHardy.zero.coeFn_toAtomicHardy.trans (coeFn_zero E q μ).symm)

end AtomicHardySpace

end TauCeti
