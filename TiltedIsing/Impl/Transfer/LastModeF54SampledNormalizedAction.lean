-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPrefactor
import all TiltedIsing.Impl.Transfer.LastModeMovingF54CanonicalStop
import Mathlib.Tactic

/-! # The normalized four-field action at the sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Combine the logarithms of the actual sampled prefix with the rescaled
terminal action and the restored bare kinetic term. The smooth deleted
logarithms cancel the Berezin field factor on this same history
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledNormalizedAction_of_terminalBounds
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (ρ cGram : ℝ) (Δuv : ℂ)
    (J : ℕ) (volume N phase det Luv Lvac Lquad : ℂ)
    (Cuv Cv Cq Ct Cact δ : ℝ) (bare : Fin 2 → ℂ) (Y : Algebra 2)
    (hshape : Y = grassmannScalarPart 2 Y • 1 + (monomialBasis 2).coord {0, 2} Y • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Y • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Y • (pair 0 0 * pair 1 1))
    (hC : grassmannScalarPart 2 Y ≠ 0)
    (hact : ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Y)⁻¹ • Y)‖ ≤ Cact * δ) :
    letI := jetF54SamplingKernel D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let G := sourceRGIntegration D g
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ
      (infraredScale D.shell j) cGram r (G.flowInput D.shell A V j)
    let deleted := 2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ))
    (∀ j ≤ J, 0 < R.Z j) →
    ‖Luv - volume * Δuv‖ ≤ Cuv * δ →
    ‖Lvac - volume * Δvac‖ ≤ Cv * δ →
    ‖Lquad + deleted - volume * lastMode_sampledQuadraticDensity D H‖ ≤ Cq * δ →
    let Lterm := Complex.log (grassmannScalarPart 2 Y)
    Complex.exp Lterm = grassmannScalarPart 2 Y →
    ‖Lterm‖ ≤ Ct * δ →
    let Δ := lastMode_sampledBulkScalar D V H ρ cGram Δuv
    let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    ∃ (r up um v : ℂ), ‖r‖ ≤ (Cuv + Cv + Cq + Ct) * δ ∧
      ‖up‖ + ‖um‖ + ‖v‖ ≤ (Cpair * Cact) * δ ∧
      ((phase * ((R.Z J : ℂ) / N)^2 * det) * Complex.exp (Luv + Lvac + Lquad)) •
        (Y * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) =
      (phase * Complex.exp (volume * Δ) * (N^2)⁻¹ * det * Complex.exp r) •
        NormedSpace.exp ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1)) := by
  intro R Dh g A G Δvac deleted hZ huv hv hq Lterm hterm ht Δ Cpair
  obtain ⟨r, hr, hpref⟩ :=
    lastMode_sampledPrefactor_of_logBounds D V H ρ cGram Δuv J volume N phase det
      Luv Lvac Lquad Lterm Cuv Cv Cq Ct δ hZ huv hv hq ht
  obtain ⟨up, um, v, haction, hcoeff⟩ := terminal_normalized_exp_of_shape Y hshape hC bare
  let U : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
    v • (pair 0 0 * pair 1 1)
  have hpair : 0 ≤ Cpair := by dsimp only [Cpair]; positivity
  refine ⟨r, up, um, v, hr, hcoeff.trans
    ((mul_le_mul_of_nonneg_left hact hpair).trans_eq (by ring)), ?_⟩
  have hK : Y * IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) = Complex.exp Lterm •
      NormedSpace.exp U := by
    change (grassmannScalarPart 2 Y)⁻¹ • Y *
      IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) = NormedSpace.exp U at haction
    rw [smul_mul_assoc] at haction
    rw [hterm, ← haction, smul_smul, mul_inv_cancel₀ hC, one_smul]
  rw [hK, smul_smul]
  have he : ((phase * ((R.Z J : ℂ) / N)^2 * det) * Complex.exp (Luv + Lvac + Lquad)) *
        Complex.exp Lterm =
      phase * Complex.exp (volume * Δ) * (N^2)⁻¹ * det * Complex.exp r := by
    change phase * Complex.exp (Luv + Lvac + Lquad + Lterm) * ((R.Z J : ℂ) / N)^2 * det =
      phase * Complex.exp (volume * Δ) * (N^2)⁻¹ * det * Complex.exp r at hpref
    rw [← hpref, Complex.exp_add (Luv + Lvac + Lquad) Lterm]
    ring
  rw [he]

end TiltedIsing.Impl.Transfer
