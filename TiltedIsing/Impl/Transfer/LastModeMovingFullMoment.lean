-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingVacuum
public import TiltedIsing.Impl.Transfer.LastModeMovingPartialBerezin
import all TiltedIsing.Impl.Transfer.LastModeMovingVacuum
import TiltedIsing.Impl.Transfer.LastModeMovingDeletedFactor
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import Mathlib.Tactic

/-! # The deleted determinant and the full stopped polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge

private theorem lastMode_cast_diagonalExp {n d : ℕ} (h : n = d) (a : Fin n → ℂ) :
    lastModeCarrierCast h (bilinearExp n (Matrix.diagonal a)) =
      bilinearExp d (Matrix.diagonal (a ∘ (finCongr h).symm)) := by
  subst d
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In the actual stopping order the deleted determinant multiplies a
Gaussian moment that preserves both selected pairs. The full selected
kinetic exponential stays outside this moment. Only the discarded
symbol enters the inverse kernel (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeMovingStoppedPolynomial_eq_deletedMoment_of_plateau
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m : ℕ}
    (order : Fin (m + 2) ≃ FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z)))
    (t Z : ℂ) (ht : t ≠ 0) (htZ : t ^ 2 = (T.scale : ℂ) / Z)
    (X : WitnessMovingRetainedAlgebra T y F z) :
    let P := sourceFastSetup F z
    let χ := witnessMovingModeCutoff T y P
    let p i := torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
    let h := (Fintype.card_congr order.symm).trans (Fintype.card_fin (m + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans order.symm)
    let e := lastModeMovingFieldChange T perm t ht
    let sel (ω : Fin 2) := (order (Fin.natAdd m ω)).val
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (rgFourierProjection (p (sel 0))) (rgFourierProjection (p (sel 1)))
    χ (sel 0) = 1 → χ (sel 1) = 1 → ΔD ≠ 0 →
    let d (j : Fin (m + 2)) :=
      t ^ 2 * (physicalDressedDispersion P (p (order j).val) / (χ (order j).val : ℂ))
    let jet (j : Fin (Fintype.card (FirstStepConvolutionSlow χ))) :=
      witnessMovingCompensatingJet P (p ((Fintype.equivFin _).symm j).val)
    let Y := ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (X * bilinearExp _ (movingSlowJetKernel jet)))
    let K := Matrix.diagonal (d ∘ Fin.castAdd 2)
    let J := firstStepJointGeneratorSplit m 2
    lastModeMovingStoppedPolynomial T y F z h e X =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        (Z / (T.scale : ℂ)) ^ 2 * ΔD) •
      (finiteVolumeShellMoment K⁻¹.transpose
        ((LinearMap.fst ℂ _ _).comp J) ((LinearMap.snd ℂ _ _).comp J) Y *
        bilinearExp 2 (Matrix.diagonal fun ν => t ^ 2 * physicalDressedDispersion P (p (sel ν)))) := by
  intro P χ p h perm e sel ΔD hp hm hΔ d jet Y K J
  let f i := physicalDressedDispersion P (p i) / (χ i : ℂ)
  let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
  let aB := lastModeFourierNormalization T * t
  let aW := t / lastModeFourierNormalization T
  have hf := lastMode_movingFreeFactor_eq_deletedDeterminant_of_plateau T y F z
    (sel 0) (sel 1) hp hm
  change firstStepConvolutionNormalization (P.mu ∘ p) χ *
    (∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \ {sel 0, sel 1}, f j) = ΔD at hf
  rw [← lastMode_moving_prod_discarded χ order f] at hf
  have hprod := right_ne_zero_of_mul (hf.symm ▸ hΔ)
  have hd (i : Fin m) : d (Fin.castAdd 2 i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht) (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i))
  have ha : aB * aW = t ^ 2 := by
    have hnorm : lastModeFourierNormalization T ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    dsimp only [aB, aW]
    field_simp
  let a (i : Fin (Fintype.card (FirstStepConvolutionSlow χ))) := f ((Fintype.equivFin _).symm i).val
  have hquad : ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (bilinearExp _ (firstStepConvolutionSlowKernel (physicalDressedDispersion P ∘ p) χ))) =
        bilinearExp (m + 2) (Matrix.diagonal d) := by
    change ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (bilinearExp _ (Matrix.diagonal a))) = _
    rw [lastMode_cast_diagonalExp, lastMode_map_diagonalExp e perm aB aW
      (lastModeMovingFieldChange_spec T perm t ht), ha]
    congr 2
    funext i
    have hi : (Fintype.equivFin _).symm ((finCongr h).symm (perm.symm i)) = order i := by
      simp [perm]
    exact congrArg (fun v : FirstStepConvolutionSlow χ => t ^ 2 * f v.val) hi
  have hsel (ν : Fin 2) : χ (sel ν) = 1 := by
    fin_cases ν
    · exact hp
    · exact hm
  have hselect : d ∘ Fin.natAdd m =
      fun ν => t ^ 2 * physicalDressedDispersion P (p (sel ν)) := by
    funext ν
    change t ^ 2 * (physicalDressedDispersion P (p (sel ν)) / (χ (sel ν) : ℂ)) = _
    rw [hsel ν, Complex.ofReal_one, div_one]
  have hjac : (LinearMap.toMatrix b b e.toLinearMap).det⁻¹ * K.det =
      (Z / (T.scale : ℂ)) ^ 2 * ∏ j : Fin m, f (order (Fin.castAdd 2 j)).val := by
    rw [Matrix.det_diagonal]
    exact lastModeMovingFieldChange_inv_mul_discardedProduct T perm t Z ht htZ
      (fun j => f (order (Fin.castAdd 2 j)).val)
  change ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization (P.mu ∘ p) χ *
    (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) •
    firstStepFastBerezinPartial m 2
      (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
        ((X * bilinearExp _ (movingSlowJetKernel jet)) *
          bilinearExp _ (firstStepConvolutionSlowKernel (physicalDressedDispersion P ∘ p) χ)))) = _
  rw [map_mul, map_mul, hquad, lastMode_partialBerezin_diagonal d hd Y, hselect, smul_smul]
  congr 1
  rw [mul_assoc (_ * _) _ K.det, hjac, ← hf]
  ring

end TiltedIsing.Impl.Transfer
