-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeCausalCorrectionConvention
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import all TiltedIsing.Impl.Transfer.LastModeMovingSampledTerminalVacuum
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout

/-! # Vacuum readout of the correction on the sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers

private theorem gridVacuum_eq_of_activeProjection {d : ℕ} (S : Finset (Fin d))
    (g : Fin d → ℂ) (hg : ∀ i, i ∉ S → g i = 0)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (X Y : Algebra d)
    (h : ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) Y) (r : ℕ) :
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (Matrix.diagonal g) P X r) =
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (Matrix.diagonal g) P Y r) := by
  let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
  let C := Matrix.diagonal g
  let moment : Algebra d →ₗ[ℂ] Algebra d := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap
  have hm (W : Algebra d) : ε (moment W) = gaussianCovarianceFunctional C W := by
    change ε (finiteVolumeShellMoment C LinearMap.id P W) = _
    simpa only [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply, ExteriorAlgebra.map_id, AlgHom.id_apply]
      using shellScalar_eq_gaussian C LinearMap.id P W
  have hpowers (n : ℕ) : ε (moment (X ^ n)) = ε (moment (Y ^ n)) := by
    rw [hm, hm, ← finiteVolumeActiveModeProjection_diagonal S g hg (X ^ n),
      ← finiteVolumeActiveModeProjection_diagonal S g hg (Y ^ n)]
    change gaussianCovarianceFunctional C (E (X ^ n)) =
      gaussianCovarianceFunctional C (E (Y ^ n))
    exact congrArg (gaussianCovarianceFunctional C)
      ((map_pow E X n).trans ((congrArg (fun z : Algebra d => z ^ n) h).trans (map_pow E Y n).symm))
  change grassmannScalarPart d (firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries moment X) r) =
    grassmannScalarPart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries moment Y) r)
  simp only [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply]
  change ε _ = ε _
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceOrdinaryLogCoefficient_map,
    firstSourceExternalMomentSeries_map, firstSourceExternalMomentSeries_map]
  simp only [hpowers]

/-- The quadratic part of the causal planar prescribed-minus-output jet
and the physical onsite correction give the same vacuum coefficients
at every order on the sampled absorbed shell. The background polynomial
is arbitrary and common to the two logarithms. Cutoff-zero modes may
be present in the grid (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalKinetic_vacuumLog_eq_of_causalStep
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hρ : 0 < ρ) (V : Algebra d) (r : ℕ) :
    let D := M.infrared
    let Dhalf := criticalHalfCutoff D
    let H := M.bulk.flow.history
    let full := criticalMatchingShell Dhalf (adaptedInfraredCutoff D 0) false
    let reference := criticalMatchingShell Dhalf (adaptedInfraredCutoff D 0) true
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ k := 1 + (R.z (k + 1) : ℂ)
    let g := criticalCausalShells Dhalf full R.z R.Z false
    let prescribed := sourceCriticalPrescribedHistory H ζ
    let s := infraredScale Dhalf.shell (j + 1)
    let output := (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory prescribed) M.bulk.initialInteraction (j + 1)).localReadout s
    let A := (JetKernel.localize Dhalf.shell.p s (prescribed.localCoefficients (j + 1))).add
      ((JetKernel.localize Dhalf.shell.p s output).smul (-1))
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let z := M.torusHistory.z (j + 1)
    let s' := infraredScale D.shell (j + 1)
    let hs' : 0 < s' := div_pos D.shell.dStar.property (by positivity)
    let κchart := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s' (z / (1 + z))
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1),
    let physical := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s'
      (witnessGridChartAlternating Γ τ hτ κ ρ s' hρ hs' κchart)
    let planar := bilinearForm d (Matrix.diagonal fun i =>
      A.symbol 1 (jetQuadraticLabels (grid i).1) (fun _ => q i))
    let Z := M.bulk.referenceNormalization
    let sampled := criticalCausalShells Dhalf full
      (fun k => if k = 0 then 0 else Z k / Z (k - 1) - 1) Z false
    let C := finiteVolumeBBFGridCovariance Γ τ grid (sampled (j + 1))
    let P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      M.torusHistory.fieldScale (j + 1) • LinearMap.id
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D M.bulk.initialInteraction) H →
    M.bulk.referenceNormalization = R.Z →
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P (V + planar) r) =
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P (V + physical) r) := by
  classical
  intro D Dhalf H full reference R ζ g prescribed s output A τ q z s' hs' κchart hτ
    physical planar Z sampled C P hstep hZ
  let S := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff D (j + 1) (q i) ≠ 0)
  have hg (i : Fin d) (hi : i ∉ S) : sampled (j + 1) (grid i).1 (q i) = 0 := by
    have hz : adaptedInfraredCutoff D (j + 1) (q i) = 0 := by simpa [S] using hi
    have hz' := adaptedCutoff_eq_zero_at_succ D (j + 1) (q i) hz
    change criticalAbsorbedShell (criticalHalfCutoff D) j _ _ false _ _ = 0
    rw [criticalAbsorbedShell_halfCutoff]
    simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff, hz, hz']
  apply gridVacuum_eq_of_activeProjection S _ hg
  simp only [map_add]
  congr 1
  obtain ⟨hbal, hread, _⟩ :=
    lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1)
      (z / (1 + z))
  have halt := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
    s' hρ hs' κchart
    ((witnessGridChartBalanced_iff_decode Γ κ ρ s' hρ hs' κchart).mp hbal) hτ
  rw [show physical = _ from halt, hread]
  apply project_diagonalCorrection_eq
  intro i hi
  have hcut := (Finset.mem_filter.mp hi).2
  change A.symbol 1 (jetQuadraticLabels (grid i).1) (fun _ => q i) = _
  rw [M.localCorrection_symbol_eq_torusSubtraction_of_causalStep j (grid i).1 (q i) hstep hZ hcut,
    ite_eq_right hcut]
  simp only [D, q, τ, z, neg_mul, div_mul_eq_mul_div]

end TiltedIsing.Impl.Transfer
