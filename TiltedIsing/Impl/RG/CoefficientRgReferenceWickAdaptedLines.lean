-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactIntegral
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceWickSymmetry
import all TiltedIsing.Impl.RG.CoefficientRgComplexReferenceWickSymmetry
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceRotation
import Mathlib.Tactic

/-! # Adapted transformations of the routed reference shell lines -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The Dirac quarter-turn phase is placed on the black leg of
each flavor. The actual covariance has its inverse. -/
@[expose] noncomputable def referenceWickQuarterTurnLegPhase (b : Fin 4) : ℂ :=
  if b = jetBlackLabel 0 then Complex.I else if b = jetBlackLabel 1 then -Complex.I else 1

/-- Reflection exchanges flavors and places the minus sign on the
black leg. Both conventions retain phase one on the white leg. -/
@[expose] def referenceWickReflectionLegPhase (b : Fin 4) : ℂ :=
  if b = jetBlackLabel 0 ∨ b = jetBlackLabel 1 then -1 else 1

/-- Conversion from the routed cycles-per-unit coordinates to angular
momentum commutes with the physical adapted symmetry, including the
minus sign in the routed Fourier convention. -/
theorem referenceWickAngularMomentum_adaptedFrequencySymmetry
    (D : AdaptedInfraredCutoffData) (R : ReferenceSamplingPlane ≃ₗᵢ[ℝ] ReferenceSamplingPlane)
    (k : ReferenceSamplingPlane) :
    referenceWickAngularMomentum (referenceAdaptedFrequencySymmetry D R k) =
      D.A.symm (referencePairCoordinates
        (R (referencePairCoordinates.symm (D.A (referenceWickAngularMomentum k))))) := by
  unfold referenceWickAngularMomentum
  rw [← map_neg, ← map_smul, referenceAdaptedFrequencySymmetry_apply]

/-- The two actual routed reference shell multipliers transform by
the inverse product of the two contracted leg phases. Both products
are nonzero. There is no restriction on the complex prescribed
normalization history in these pointwise identities
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgReferenceRoutedLine_adaptedPhases
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (w : Fin 2)
    (k : ReferenceSamplingPlane) :
    let L v x := criticalComplexShells D z true j v (referenceWickAngularMomentum x)
    let T := referenceAdaptedFrequencySymmetry D referenceSamplingQuarterTurn
    let S := referenceAdaptedFrequencySymmetry D referenceSamplingFlavorReflection
    let c := referenceWickQuarterTurnLegPhase (jetBlackLabel w) *
      referenceWickQuarterTurnLegPhase (jetWhiteLabel w)
    let d := referenceWickReflectionLegPhase (jetBlackLabel w) *
      referenceWickReflectionLegPhase (jetWhiteLabel w)
    c ≠ 0 ∧ d ≠ 0 ∧
      L w (T k) = c⁻¹ * L w k ∧ L (1 - w) (S k) = d⁻¹ * L w k := by
  intro L T S c d
  have hc : c = if w = 0 then Complex.I else -Complex.I := by
    fin_cases w <;> simp [c, referenceWickQuarterTurnLegPhase, jetBlackLabel, jetWhiteLabel]
  have hd : d = -1 := by
    fin_cases w <;> simp [d, referenceWickReflectionLegPhase, jetBlackLabel, jetWhiteLabel]
  have hr : c⁻¹ = if w = 0 then -Complex.I else Complex.I := by
    fin_cases w <;> simp [hc, Complex.inv_I]
  refine ⟨?_, by simp [hd], ?_, ?_⟩
  · fin_cases w <;> simp [hc]
  · dsimp only [L, T]
    rw [referenceWickAngularMomentum_adaptedFrequencySymmetry, referenceSamplingQuarterTurn_coordinates,
      ContinuousLinearEquiv.apply_symm_apply, hr]
    simpa only [D.A.symm_apply_apply] using
      (criticalComplexReferenceShell_adaptedPhases D z j w (D.A (referenceWickAngularMomentum k))).1
  · dsimp only [L, S]
    rw [referenceWickAngularMomentum_adaptedFrequencySymmetry,
      referenceSamplingFlavorReflection_coordinates, ContinuousLinearEquiv.apply_symm_apply, hd]
    simpa only [D.A.symm_apply_apply, inv_neg, inv_one, neg_one_mul] using
      (criticalComplexReferenceShell_adaptedPhases D z j w (D.A (referenceWickAngularMomentum k))).2

/-- The retained plus quadratic word has the two phases used by the
common scalar slope identity. The products include both slots. -/
theorem coefficientRgReferenceQuadraticWord_adaptedPhases :
    (∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels 0 i)) = Complex.I ∧
      (∏ i, referenceWickReflectionLegPhase (jetQuadraticLabels 0 i)) = -1 := by
  simp [Fin.prod_univ_two, referenceWickQuarterTurnLegPhase, referenceWickReflectionLegPhase,
    jetQuadraticLabels, jetBlackLabel, jetWhiteLabel]

end TiltedIsing.Impl.RG
