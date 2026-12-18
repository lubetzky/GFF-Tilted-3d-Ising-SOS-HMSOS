-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledBareBounds
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactShells
public import TiltedIsing.Impl.Transfer.LastModeF54SampledNormalizedAction
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSignedReadout
public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationLastMode
import TiltedIsing.Impl.Transfer.LastModeFourierPhase
import Mathlib.Tactic

/-! # Canonical normalization data from the sampled four-field polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- The prefactor in the actual site-to-Fourier gauge. The logarithmic
remainder is measured at the same scalar and selected pair as the
partition identity (eq. (5.43) [`eq:last-mode-prefactor`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
@[expose] def LastModeSampledFourierPrefactor
    {T : RGTorusShape} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {Δ Z₀ : ℂ} {ρ : ℝ}
    (data : WitnessLastModeZeroSource T y Dk Δ Z₀ ρ) : Prop :=
  let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
    Dk data.plusMode data.minusMode
  ∃ r : ℂ, ‖r‖ ≤ ρ ∧
    data.prefactor = (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      Complex.exp ((rgTorusVolume T : ℂ) * Δ) * ((T.scale : ℂ) ^ 2)⁻¹ * det * Complex.exp r

set_option backward.isDefEq.respectTransparency false in
/-- The normalized sampled action supplies the zero-source datum consumed
by the canonical normalization inequality. Both centers, the deleted pair,
and the bare coefficients are read from the same stopped sampled chart
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem lastMode_sampledCanonicalReadout_of_stoppedPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
    (w : LiquidHoneycombWeights) (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (Dk : FourierTorus → ℂ)
    (hzeros : ∀ k, Dk k = 0 ↔
      k = rgFourierProjection (D.shell.p 0) ∨ k = rgFourierProjection (D.shell.p 1))
    (hnear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν))
    (hne : S.mode 0 ≠ S.mode 1)
    (ρ cGram : ℝ) (Δuv Luv Lvac Lquad : ℂ)
    (Cuv Cv Cq Ct Cact δ : ℝ) (Y : Algebra 2)
    (hshape : Y = grassmannScalarPart 2 Y • 1 + (monomialBasis 2).coord {0, 2} Y • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Y • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Y • (pair 0 0 * pair 1 1))
    (hC : grassmannScalarPart 2 Y ≠ 0)
    (hact : ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Y)⁻¹ • Y)‖ ≤ Cact * δ)
    (hterm : Complex.exp (Complex.log (grassmannScalarPart 2 Y)) = grassmannScalarPart 2 Y)
    (htermBound : ‖Complex.log (grassmannScalarPart 2 Y)‖ ≤ Ct * δ) :
    letI := jetF54SamplingKernel D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let G := sourceRGIntegration D g
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ
      (infraredScale D.shell j) cGram r (G.flowInput D.shell A V j)
    let J := S.J
    let N : ℂ := T.scale
    let volume : ℂ := rgTorusVolume T
    let deleted := 2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ))
    let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk (S.mode 0) (S.mode 1)
    let bare (ν : Fin 2) :=
      let L := linearDispersion D.shell ν (S.q ν)
      N * (L + (localDispersion D.shell ν (S.q ν) - L) / (R.Z J : ℂ))
    let Z₀ := rgBerezin F β hβ ξ hξ T hT w y hy.1 (fun _ => 0)
    (∀ j ≤ J, 0 < R.Z j) →
    ‖Luv - volume * Δuv‖ ≤ Cuv * δ →
    ‖Lvac - volume * Δvac‖ ≤ Cv * δ →
    ‖Lquad + deleted - volume * lastMode_sampledQuadraticDensity D H‖ ≤ Cq * δ →
    Z₀ = berezin 2 (((phase * ((R.Z J : ℂ) / N)^2 * det) *
      Complex.exp (Luv + Lvac + Lquad)) •
        (Y * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)))) →
    let Δ := lastMode_sampledBulkScalar D V H ρ cGram Δuv
    let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ data : WitnessLastModeZeroSource T y Dk Δ Z₀ ((Cuv + Cv + Cq + Ct) * δ),
      data.plusZero = rgFourierProjection (D.shell.p 0) ∧
      data.minusZero = rgFourierProjection (D.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ (Cpair * Cact) * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data := by
  intro R Dh g A G Δvac J N volume deleted phase det bare Z₀ hZ hu hv hq hpart Δ Cpair
  obtain ⟨r, up, um, v, hr, herror, heq⟩ :=
    lastMode_sampledNormalizedAction_of_terminalBounds D V H ρ cGram Δuv J volume N phase det
      Luv Lvac Lquad Cuv Cv Cq Ct Cact δ bare Y hshape hC hact hZ hu hv hq hterm htermBound
  let U : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
    v • (pair 0 0 * pair 1 1)
  let prefactor := phase * Complex.exp (volume * Δ) * (N^2)⁻¹ * det * Complex.exp r
  refine ⟨⟨rgFourierProjection (D.shell.p 0), rgFourierProjection (D.shell.p 1), hzeros,
      S.mode 0, S.mode 1, hnear 0, hnear 1, hne, prefactor, U, ⟨_, _, _, rfl⟩,
      ?_, ?_⟩, rfl, rfl, rfl, rfl, up, um, v, herror, rfl, ⟨r, hr, rfl⟩⟩
  · refine ⟨phase, r, ?_, hr, rfl⟩
    simp only [phase, norm_inv, lastMode_fourierJacobian_norm, inv_one]
  · rw [hpart, heq, map_smul, smul_eq_mul]

end TiltedIsing.Impl.Transfer
