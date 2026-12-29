/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.Commutator
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Continuous
public import TauCeti.Examples.NumberTheory.GaloisRepresentation.FrobeniusDensity.Cyclotomic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.PrimePowerLevel
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Symmetric
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.NormalClosure
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Cusp
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PadicCharacter
public import TauCeti.NumberTheory.ClassFieldTheory.Global.TameProductFormula
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Ramification
public import TauCeti.NumberTheory.Cyclotomic.Inertia
public import TauCeti.NumberTheory.Cyclotomic.Kolyvagin.Derivative.Cocycles
public import TauCeti.NumberTheory.Cyclotomic.Kolyvagin.Exponent
public import TauCeti.NumberTheory.Cyclotomic.Kolyvagin.Reciprocity
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter.CyclotomicPow
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter.KroneckerWeber
public import TauCeti.NumberTheory.GaloisRepresentation.ComplexConjugationPrime
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenCocycleValues
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.PrimeTriangle
public import TauCeti.NumberTheory.GaloisRepresentation.TaylorWilesDatum.Existence
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Cyclotomic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation
public import TauCeti.RepresentationTheory.SurfaceGroup.SO3
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CrossedHom
public meta import Batteries.Linter.Simp

/-! # Probe -/

set_option linter.privateModule false

open Lean Meta in
run_meta do
  let mut msg := m!"PROBE"
  for d in [`TauCeti.localModularCyclotomicCharacter_mul, `TauCeti.localModularCyclotomicCharacter_inv,
      `TauCeti.localModularCyclotomicCharacter_restrictScalars_eq_one,
      `MonoidHom.map_commutatorElement_eq_one, `ValuationSubring.restrictScalars_smul,
      `ValuationSubring.isFrob_restrictScalars_iff] do
    let r ← Batteries.Linter.simpNF.test d
    match r with
    | none => msg := msg ++ m!"\n  {d}: simpNF ok"
    | some e => msg := msg ++ m!"\n  {d}: simpNF COMPLAINS {e}"
  logError msg

open scoped commutatorElement

example {G A : Type*} [Group G] [CommGroup A] (f : G →* A) (a b : G) : f ⁅a, b⁆ = 1 := by simp

example {G A : Type*} [Group G] [CommMonoid A] (f : G →* A) (a b : G) : f ⁅a, b⁆ = 1 := by simp

example (K : Type*) [Field K] (N : ℕ) [NeZero (N : K)] (σ τ : Gal(AlgebraicClosure K/K)) :
    TauCeti.localModularCyclotomicCharacter K N (τ * σ * τ⁻¹ : Gal(AlgebraicClosure K/K)) =
      TauCeti.localModularCyclotomicCharacter K N σ := by simp

open IntermediateField in
example (K : Type*) [Field K] (N : ℕ) [NeZero (N : K)] {ζ : AlgebraicClosure K}
    (hζ : IsPrimitiveRoot ζ N) (g : AlgebraicClosure K ≃ₐ[K⟮ζ⟯] AlgebraicClosure K) :
    TauCeti.localModularCyclotomicCharacter K N (g.restrictScalars K) = 1 := by simp [hζ]
