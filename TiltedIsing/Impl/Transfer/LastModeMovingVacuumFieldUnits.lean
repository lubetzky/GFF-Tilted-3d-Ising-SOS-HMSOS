-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.Transfer.LastModeMovingCausalRescaling
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # Orderwise transfer of the vacuum to the normalized incoming fields -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

/-- The change to normalized incoming fields commutes with each connected
vacuum coefficient. The left uses the covariance multiplied by the
square of the field factor, as in the physical stopped history. The right
uses the causal shell covariance and rescales the whole incoming interaction
including its kinetic insertion (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_vacuumLogCoefficient_eq_in_outputFields
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (t : ℂ) (V : Algebra d) (r : ℕ) :
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (t ^ 2 • C) f V r) =
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C LinearMap.id
        (ExteriorAlgebra.map f V) r) := by
  intro f
  have hmoment (X : Algebra d) :
      finiteVolumeShellMoment (t ^ 2 • C) LinearMap.id f X =
        finiteVolumeShellMoment C LinearMap.id LinearMap.id (ExteriorAlgebra.map f X) := by
    rw [← lastMode_shellMoment_eq_scaledNoiseCovariance C t X]
    rw [← finiteVolumeShellMoment_restrict]
    simp only [LinearMap.id_comp]
    rfl
  have hseries :
      firstSourceExternalMomentSeries ((externalCovarianceFunctional (t ^ 2 • C)).comp
        (ExteriorAlgebra.map (LinearMap.id.prod f)).toLinearMap) V =
      firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
        (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap)
        (ExteriorAlgebra.map f V) := by
    ext k
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, ← map_pow]
    exact congrArg (((k.factorial : ℂ)⁻¹) • ·) (hmoment (V ^ k))
  unfold finiteVolumeBBFGridLogCoefficient
  rw [hseries]

/-- A scalar coefficient ignores rescaling of the output variables at
the same shell. This is an orderwise identity, so absolute summability
of the vacuum series transfers with the coefficients (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_vacuumLogCoefficient_outputMap
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V : Algebra d) (r : ℕ) :
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P V r) =
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C LinearMap.id V r) := by
  let φ := ExteriorAlgebra.map P
  have hseries :
      PowerSeries.map φ.toRingHom
        (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap) V) =
      firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
        (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap) V := by
    rw [firstSourceExternalMomentSeries_map]
    ext k
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    apply congrArg (((k.factorial : ℂ)⁻¹) • ·)
    have h := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C P)
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) (V ^ k))
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
    exact h.symm
  unfold finiteVolumeBBFGridLogCoefficient
  rw [← hseries, ← firstSourceOrdinaryLogCoefficient_map, grassmannScalarPart_exteriorMap]

/-- The shell vacuum used in the stopped readout is the one for the
unscaled causal multiplier after changing to the outgoing field units
of the previous shell (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_gridVacuumLogCoefficient_eq_in_outputFields
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {d : ℕ} (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (g : Fin 2 → ℝ × ℝ → ℂ) (t : ℂ) (V : Algebra d) (r : ℕ) :
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t ^ 2 * g ν q)) f V r) =
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (ExteriorAlgebra.map f V) r) := by
  intro f
  have hC : finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t ^ 2 * g ν q) =
      t ^ 2 • finiteVolumeBBFGridCovariance Γ τ grid g := by
    rw [finiteVolumeBBFGridCovariance, finiteVolumeBBFGridCovariance, ← Matrix.diagonal_smul]
    rfl
  rw [hC]
  exact lastMode_vacuumLogCoefficient_eq_in_outputFields _ t V r

end TiltedIsing.Impl.Transfer
