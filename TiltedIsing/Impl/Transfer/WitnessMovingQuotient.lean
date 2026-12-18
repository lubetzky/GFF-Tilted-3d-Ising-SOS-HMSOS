-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialIntegration
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import Mathlib.Tactic

/-! # Normalized marked integration at the matched first-step cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- An exterior plateau on the Brillouin torus is a plateau on the actual positive-cutoff
Berezin modes. The two profile conventions agree on the closed Fourier square. -/
theorem witnessMovingRetained_externalPlateau_of_periodicPlateau
    (T : RGTorusShape) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup)
    (hplateau : ∀ k, physicalDispersionCutoff P k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
        (2 * cut.cutoff.d.1) k = 1)
    (j : Fin (Fintype.card (FirstStepConvolutionSlow (witnessMovingModeCutoff T y P)))) :
    torusFirstStepActualExternalSymbol cut y 0 ((torusFirstStepCharacterModeIndex T).symm
      (witnessMovingRetainedEmbedding T y P j)) = 1 := by
  let i := (Fintype.equivFin (FirstStepConvolutionSlow (witnessMovingModeCutoff T y P))).symm j
  let η := (torusFirstStepCharacterModeIndex T).symm i.val
  let p := torusFirstStepActualModeMomentum y η
  have hp : p ∈ momentumSquare := torusFirstStepActualModeMomentum_mem y η
  have hχ : 0 < physicalDispersionCutoff P p := i.property
  have hd : 0 < 2 * cut.cutoff.d.1 := mul_pos two_pos cut.cutoff.d.property
  have h := hplateau p hχ.ne'
  rw [firstStepFamilyPeriodicExternal,
    firstStepFamily_centered_eq_on_square _
      (firstStepFamily_external_zero_boundary cut.cutoff.weights cut.profile.support hd
        cut.externalSupportInsideFourierBoundary) p hp] at h
  change kasteleynSymbol cut.cutoff.weights p ^ (0 : ℕ) *
    firstIntegrationExternalCutoffSymbol cut.cutoff.weights cut.profile.toFun
      (2 * cut.cutoff.d.1) p = 1
  simpa only [pow_zero, one_mul] using h

/-- Removing the spatial degree weight is compensated by using the unit-weight output map. -/
theorem witnessSpatialOutputToEmbedding_eq_comp_scale {T : RGTorusShape} {d k : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    witnessSpatialOutputToEmbedding y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) slow out =
      (witnessSpatialOutputToEmbedding y (1 / Real.sqrt cut.cutoff.d.1)
        (1 * Real.sqrt cut.cutoff.d.1) slow out).comp
        (gaussianDiagonalScale fun _ => (c : ℂ)⁻¹) := by
  apply LinearMap.ext
  intro v
  simp only [witnessSpatialOutputToEmbedding, LinearMap.comp_apply]
  congr 1
  apply Prod.ext <;> funext i <;>
    simp only [LinearMap.coe_mk, AddHom.coe_mk, gaussianDiagonalScale, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> split_ifs <;> push_cast <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The normalized coefficient of the once-marked matched Gaussian integration is the
retained-mode image of the unit-weight spatial kernel (Proposition 5.46 [`prop:witness-first-integration`]).
Both integrals hold the matched family member fixed. -/
theorem witnessMovingQuotient_eq_unitSpatialOutput_of_plateau_and_unit
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
        (2 * cut.cutoff.d.1) k = 1)
    (hunit : IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    let U := torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)
    let B := overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs
      cut.cutoff.weights y
    let slow := witnessMovingRetainedEmbedding T y (sourceFastSetup F z)
    Ring.inverse (witnessMovingIntegration T y F z (IsNilpotent.exp U)) *
        witnessMovingIntegration T y F z (B * IsNilpotent.exp U) =
      ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y (1 / Real.sqrt cut.cutoff.d.1)
          (1 * Real.sqrt cut.cutoff.d.1) slow out)
        (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out) := by
  intro U B slow
  let rB := c / Real.sqrt cut.cutoff.d.1
  let rW := c * Real.sqrt cut.cutoff.d.1
  let J := ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y rB rW slow out)
  let H := ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
  let S := ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW slow out)
  let G := externalCovarianceFunctional (d := d) (witnessMovingPhysicalSiteCovariance T F z y)
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  let XB := witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out
  have hp := witnessMovingRetained_externalPlateau_of_periodicPlateau T cut y
    (sourceFastSetup F z) hplateau
  have he : J (NormedSpace.exp Z) = H (IsNilpotent.exp U) := by
    have hJ := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) J
      J.toLinearMap.continuous_of_finiteDimensional Z (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top Z 0)
    have hH := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) H
      H.toLinearMap.continuous_of_finiteDimensional U (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top U 0)
    have hU : NormedSpace.exp U = IsNilpotent.exp U := by
      obtain ⟨k, hk⟩ := torusFirstStep_rgInsertion_isNilpotent D β ξ hT cut.cutoff.weights y (fun _ => 0)
      change U ^ k = 0 at hk
      rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
      exact tsum_eq_sum (s := Finset.range k) (fun i hi => by
        have hki : k ≤ i := by simpa using hi
        simp [pow_eq_zero_of_le hki hk])
    rw [hJ, show J Z = H U from witnessSpatialInteraction_map_toEmbedding_of_plateau
      D β ξ hT cut y c hc out slow hp, ← hH, hU]
  have hB : J (XB * NormedSpace.exp Z) = H (B * IsNilpotent.exp U) := by
    rw [map_mul, map_mul, he]
    rw [show J XB = H B from witnessSpatialInsertion_map_toEmbedding_of_plateau
      D marked β hβ ξ hξ T hT x s hs cut y c hc out slow hp]
  rw [show witnessMovingIntegration T y F z (IsNilpotent.exp U) = S (G (NormedSpace.exp Z)) from
    witnessMovingIntegration_eq_map_of_spatial F z y rB rW out _ _ he,
    show witnessMovingIntegration T y F z (B * IsNilpotent.exp U) =
      S (G (XB * NormedSpace.exp Z)) from
    witnessMovingIntegration_eq_map_of_spatial F z y rB rW out _ _ hB,
    ← witness_map_ringInverse S hunit, ← map_mul]
  unfold S rB rW
  rw [witnessSpatialOutputToEmbedding_eq_comp_scale cut, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply]
  rfl

end

end TiltedIsing.Impl.Transfer
end
