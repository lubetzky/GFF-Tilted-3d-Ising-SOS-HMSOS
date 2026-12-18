-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalKineticVacuum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory

/-! # Vacuum comparison on the same stopped history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers

set_option backward.isDefEq.respectTransparency false in
/-- From the bare annulus through the last absorbed shell, replacing the
physical torus correction by the planar local subtraction leaves the
entire vacuum logarithm unchanged. The background charts, covariances and
field changes use the same stopped history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalKinetic_stoppedVacuumLog_eq_of_causalStep
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (Jstop : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hρ : 0 < ρ) (U : ℕ → FiniteVolumeJetChart Γ) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let H := M.bulk.flow.history
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let g := criticalCausalShells Dh full R.z R.Z false
    let P := sourceCriticalPrescribedHistory H ζ
    let Z := M.bulk.referenceNormalization
    let sampled := criticalCausalShells Dh full
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let s := infraredScale D.shell
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1),
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let physical : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1))
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1))
            (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
    let planar : ℕ → Algebra d
      | 0 => 0
      | j + 1 =>
        let t := infraredScale Dh.shell (j + 1)
        let output := (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) M.bulk.initialInteraction (j + 1)).localReadout t
        let K := (JetKernel.localize Dh.shell.p t (P.localCoefficients (j + 1))).add
          ((JetKernel.localize Dh.shell.p t output).smul (-1))
        bilinearForm d (Matrix.diagonal fun i =>
          K.symbol 1 (jetQuadraticLabels (grid i).1) (fun _ => q i))
    let vac j X r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid (sampled j))
      (M.torusHistory.fieldScale j • LinearMap.id) X r)
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D M.bulk.initialInteraction) H →
    Z = R.Z →
    (∑ j ∈ Finset.range (Jstop + 1), ∑' r, vac j (read j (U j) + planar j) r) =
      ∑ j ∈ Finset.range (Jstop + 1), ∑' r, vac j (read j (U j + physical j)) r := by
  intro D Dh H full reference R ζ g P Z sampled τ q s hs hτ read physical planar vac hstep hZ
  apply Finset.sum_congr rfl
  intro j _
  apply tsum_congr
  intro r
  cases j with
  | zero => simp only [planar, physical, add_zero]
  | succ j =>
    have hadd : read (j + 1) (U (j + 1) + physical (j + 1)) =
        read (j + 1) (U (j + 1)) + read (j + 1) (physical (j + 1)) :=
      finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s (j + 1))
        (U (j + 1)) (physical (j + 1))
    rw [hadd]
    exact M.causalKinetic_vacuumLog_eq_of_causalStep j Γ θ hθ grid κ ρ hρ
      (read (j + 1) (U (j + 1))) r hτ hstep hZ

end TiltedIsing.Impl.Transfer
