-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaStopping
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
import TiltedIsing.Impl.RG.TorusFirstStepActualConvolution

/-! # Exact stopping on the moving convolution carrier -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- Integrate the discarded moving modes in an arbitrary common field frame.
The multiplier includes the fast normalization, the Fourier Jacobian and
the stopping coordinate Jacobian (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def lastModeMovingStoppedPolynomial
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m : ℕ}
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (X : WitnessMovingRetainedAlgebra T y F z) : Algebra 2 :=
  let P := sourceFastSetup F z
  let p := fun i => torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
  let χ := witnessMovingModeCutoff T y P
  let n := Fintype.card (FirstStepConvolutionSlow χ)
  let jet := fun j : Fin n => witnessMovingCompensatingJet P
    (p ((Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j))
  let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
  let normalization := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization (P.mu ∘ p) χ
  (normalization * (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) •
    firstStepFastBerezinPartial m 2
      (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
        ((X * bilinearExp n (movingSlowJetKernel jet)) *
          bilinearExp n (firstStepConvolutionSlowKernel (physicalDressedDispersion P ∘ p) χ))))

private theorem lastModeMoving_partial_berezin {n m : ℕ} (h : n = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2)) (X : Algebra n) :
    let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
    berezin 2 (firstStepFastBerezinPartial m 2
      (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h X))) =
      (LinearMap.toMatrix b b e.toLinearMap).det * berezin n X := by
  subst n
  intro b
  rw [← firstStepFastBerezin_fubini]
  change berezin (m + 2) (ExteriorAlgebra.map e.toLinearMap X) = _
  rw [diracBerezin_map_linear, LinearMap.det_toMatrix]

/-- The moving stopped polynomial has the exact unnormalized moving readout
as its remaining Berezin integral. No selected dispersion value is inverted. -/
theorem lastModeMovingStoppedPolynomial_berezin
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m : ℕ}
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (X : WitnessMovingRetainedAlgebra T y F z) :
    berezin 2 (lastModeMovingStoppedPolynomial T y F z h e X) =
      witnessMovingRetainedReadout T y F z X := by
  unfold lastModeMovingStoppedPolynomial witnessMovingRetainedReadout
  dsimp only
  rw [map_smul, smul_eq_mul, lastModeMoving_partial_berezin]
  rw [mul_assoc, ← mul_assoc (_ : ℂ)⁻¹, inv_mul_cancel₀
    (LinearEquiv.isUnit_det e _ _).ne_zero, one_mul]

/-- At zero source the stopped polynomial on the literal moving cutoff
integrates to the twisted partition function (Proposition 5.37 [`prop:last-mode-source-formula`]).
The bare symbol equality is the moving-family identification used by the
exact first integration. -/
theorem lastModeMovingStoppedPolynomial_berezin_eq_rgBerezin_of_bareSymbol
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
    (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol w) {m : ℕ}
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2)) :
    berezin 2 (lastModeMovingStoppedPolynomial T y F z h e
      (witnessMovingIntegration T y F z
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y (fun _ => 0))))) =
      rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0) := by
  rw [lastModeMovingStoppedPolynomial_berezin]
  simpa only [witnessMovingUnnormalizedInsertion, mul_one] using
    witnessMovingUnnormalizedInsertion_one_eq_of_bareSymbol D β hβ ξ hξ T hT w y hy F z hw

end TiltedIsing.Impl.Transfer
