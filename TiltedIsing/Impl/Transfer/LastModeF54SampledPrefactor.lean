-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSmoothQuadrature
public import TiltedIsing.Impl.Transfer.LastModeMovingUniformResidualGrid
import Mathlib.Tactic

/-! # Extensively normalized prefactor for the sampled stopped history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

set_option backward.isDefEq.respectTransparency false in
/-- Combine the ultraviolet, sampled vacuum, discarded quadratic and
terminal scalar logarithms on the sampled normalization. The selected
smooth deletions cancel its Berezin Jacobian and leave exactly `N⁻²`.
The bulk scalar is computed from the planar compensated input before
the torus and character are chosen (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledPrefactor_of_logBounds
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (ρ cGram : ℝ) (Δuv : ℂ)
    (J : ℕ) (volume N phase det Luv Lvac Lquad Lterm : ℂ)
    (Cuv Cv Cq Ct δ : ℝ) :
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
    ‖Lterm‖ ≤ Ct * δ →
    let Δ := lastMode_sampledBulkScalar D V H ρ cGram Δuv
    ∃ r : ℂ, ‖r‖ ≤ (Cuv + Cv + Cq + Ct) * δ ∧
      phase * Complex.exp (Luv + Lvac + Lquad + Lterm) * ((R.Z J : ℂ) / N)^2 * det =
        phase * Complex.exp (volume * Δ) * (N^2)⁻¹ * det * Complex.exp r := by
  intro R Dh g A G Δvac deleted hZ huv hv hq ht Δ
  let r := (Luv - volume * Δuv) + (Lvac - volume * Δvac) +
    (Lquad + deleted - volume * lastMode_sampledQuadraticDensity D H) + Lterm
  have hr : ‖r‖ ≤ (Cuv + Cv + Cq + Ct) * δ :=
    (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add huv hv)) hq)) ht).trans_eq (by ring))
  refine ⟨r, hr, ?_⟩
  have he : Luv + Lvac + Lquad + Lterm = volume * Δ + r + (-deleted) := by
    change _ = volume * (Δuv + Δvac + lastMode_sampledQuadraticDensity D H) + r + (-deleted)
    dsimp only [r]
    ring
  have hcancel : Complex.exp (-deleted) * ((R.Z J : ℂ) / N)^2 = (N^2)⁻¹ :=
    lastMode_sampledDeletedLogs_cancel_jacobian D H J N hZ
  rw [he, Complex.exp_add, Complex.exp_add]
  calc
    _ = (phase * Complex.exp (volume * Δ) * det * Complex.exp r) *
        (Complex.exp (-deleted) * ((R.Z J : ℂ) / N)^2) := by ring
    _ = _ := by rw [hcancel]; ring

end TiltedIsing.Impl.Transfer
