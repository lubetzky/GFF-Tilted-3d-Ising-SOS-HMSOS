-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSpectrum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickNoAlias
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffFourier
import Mathlib.Tactic

/-! # Reciprocal branches of an inherited Wick graph -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceWickAngularMomentum_add (p q : ReferenceSamplingPlane) :
    referenceWickAngularMomentum (p + q) =
      referenceWickAngularMomentum p + referenceWickAngularMomentum q := by
  simp only [referenceWickAngularMomentum, neg_add, smul_add, map_add]

private theorem referenceWickAngularMomentum_reciprocal (m : Fin 2 → ℤ) :
    InfraredReciprocalMomentum (referenceWickAngularMomentum (referenceLatticePoint m)) := by
  refine ⟨-m 0, -m 1, ?_⟩
  apply Prod.ext
  · change 2 * Real.pi * (-(m 0 : ℝ)) = 2 * Real.pi * ((-m 0 : ℤ) : ℝ)
    rw [Int.cast_neg]
  · change 2 * Real.pi * (-(m 1 : ℝ)) = 2 * Real.pi * ((-m 1 : ℤ) : ℝ)
    rw [Int.cast_neg]

/-- The character of an actual lattice displacement is unchanged by
shifting its routed momentum by an integer reciprocal image. -/
theorem referenceLatticeFourierPairing_exp_add_lattice
    (p : ReferenceSamplingPlane) (m x : Fin 2 → ℤ) :
    Complex.exp (referenceLatticeFourierPairing (p + referenceLatticePoint m) x) =
      Complex.exp (referenceLatticeFourierPairing p x) := by
  rw [← referenceWickAngularMomentum_character, referenceWickAngularMomentum_add,
    renormalizedLatticeCharacter_add_momentum, referenceWickAngularMomentum_character,
    renormalizedLatticeCharacter_eq_one_of_reciprocal (referenceWickAngularMomentum_reciprocal m),
    mul_one]

/-- The periodized tree line is the signed phase-weighted sum over
its individual reciprocal images. Each term uses the same momentum
in its lattice character and in its spectrum, allowing the internal
position sum on that branch to be read as an incoming symbol. -/
theorem referencePeriodizedTorus_mul_routedCharacter_eq_imageSum
    (p : ReferenceSamplingPlane) (b : Fin 2 → ℤ) (f : ReferenceSamplingPlane → ℂ) :
    Complex.exp (referenceLatticeFourierPairing p b) *
      referencePeriodizedTorus (fun y => f (WithLp.toLp 2 y)) (fun j => (p j : UnitAddCircle)) =
      ∑ s : ReferenceShift × ReferenceShift,
        Complex.exp (referenceLatticeFourierPairing (referenceShiftAt p s) b) * f (referenceShiftAt p s) := by
  rw [referencePeriodizedTorus_eq_shiftSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨m, hm⟩ := referenceShiftAt_reciprocal p s
  rw [hm, referenceLatticeFourierPairing_exp_add_lattice]

/-- The full periodized routed product is a sum over choices of
reciprocal momentum for each tree line. Independent loop momenta
are fixed, and the phase on each tree line follows its own shifted
momentum (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.periodizedTreeProduct_eq_imageSum
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (b : Fin q → Fin 2 → ℤ)
    (f : Fin q → ReferenceSamplingPlane → ℂ)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
    let p := G.routeMomenta a k
    let T := {v : V // v ≠ G.root}
    let t (s : T → ReferenceShift × ReferenceShift) (v : T) :=
      referenceShiftAt (p (G.parentLine v)) (s v)
    (∏ v : T, Complex.exp (referenceLatticeFourierPairing (p (G.parentLine v)) (b (G.parentLine v))) *
      referencePeriodizedTorus (fun x => f (G.parentLine v) (WithLp.toLp 2 x))
        (fun i => (p (G.parentLine v) i : UnitAddCircle))) =
      ∑ s : T → ReferenceShift × ReferenceShift,
        ∏ v : T, Complex.exp (referenceLatticeFourierPairing (t s v) (b (G.parentLine v))) *
          f (G.parentLine v) (t s v) := by
  intro p T t
  simp_rw [referencePeriodizedTorus_mul_routedCharacter_eq_imageSum]
  rw [Fintype.prod_sum]

end TiltedIsing.Impl.RG
