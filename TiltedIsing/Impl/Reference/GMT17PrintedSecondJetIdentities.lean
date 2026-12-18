-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondActualPrefix
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointMoments
public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveValue

/-! # Conserving jet identities for the second printed successor

The comparison is at the two readouts of (6.17) and (6.33), pp. 49–51.
The unary continuations in (6.58), p. 58, can have nonzero all-slow
remainders on a neighborhood of the origin. Their first diagonal
derivative and their constant quartic coefficient are the quantities
used here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The fast part of the second point expansion, using the generated
predecessor, its kinetic subtraction and its incoming ratio. -/
noncomputable def secondOutgoingPoint (a : ℝ) : PlaneKernel :=
  secondPointFast (planePrepared (secondIncomingPoint a)) (planeRatio (secondIncomingPoint a)) 0

/-- The identification of the printed horizontal diagonal readout with
the first moment of the fast point expansion. -/
def SecondDiagonalIdentity : Prop :=
  ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r →
    ∀ (w₁ z₁ : ℝ) (U : Action 2) (ell₂ z₂ : ℝ),
      (z₁ : ℂ) = planeRatio (secondIncomingPoint a) →
      (w₁ : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      Functional.Step a 1 ![(bareCoordinate a, 0), (w₁, z₁)] U →
      Jets 2 U ell₂ z₂ →
      (z₂ : ℂ) = planeRatio (secondOutgoingPoint a)

/-- The identification of the printed ordered quartic readout with
the normalized local carry plus the fast point quartic. -/
def SecondQuarticIdentity : Prop :=
  ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r →
    ∀ (w₁ z₁ : ℝ) (U : Action 2) (ell₂ z₂ : ℝ),
      (z₁ : ℂ) = planeRatio (secondIncomingPoint a) →
      (w₁ : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      Functional.Step a 1 ![(bareCoordinate a, 0), (w₁, z₁)] U →
      Jets 2 U ell₂ z₂ →
      (ell₂ : ℂ) = (w₁ : ℂ) + planeEll (secondOutgoingPoint a)

end TiltedIsing.Impl.Reference.GMT17Printed
