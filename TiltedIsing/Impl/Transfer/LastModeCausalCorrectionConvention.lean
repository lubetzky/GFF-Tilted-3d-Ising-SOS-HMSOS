-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeCausalLocalCorrection
import Mathlib.Tactic

/-! # Comparing the local correction in the two exterior conventions -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

/-- The planar slope correction and the physical torus subtraction
have the same symbol at every active mode, in the outgoing field units
(§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.localCorrection_symbol_eq_torusSubtraction_of_causalStep
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ) (ω : Fin 2) (q : ℝ × ℝ) :
    let D := criticalHalfCutoff M.infrared
    let H := M.bulk.flow.history
    let full := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) false
    let reference := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) true
    let V := M.bulk.initialInteraction
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.infrared H.lambda)
    let ζ k := 1 + (R.z (k + 1) : ℂ)
    let g := criticalCausalShells D full R.z R.Z false
    let prescribed := sourceCriticalPrescribedHistory H ζ
    let s := infraredScale D.shell (j + 1)
    let output := (coefficientRgSampledIntegratedKernel M.infrared g (criticalOuterHistory prescribed) V (j + 1)).localReadout s
    let coeff := prescribed.localCoefficients (j + 1)
    let A := (JetKernel.localize D.shell.p s coeff).add
      ((JetKernel.localize D.shell.p s output).smul (-1))
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta M.infrared V) H →
    M.bulk.referenceNormalization = R.Z →
    adaptedInfraredCutoff M.infrared (j + 1) q ≠ 0 →
    A.symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
      (if adaptedInfraredCutoff M.infrared (j + 1) q = 0 then 0 else
        -(M.torusHistory.z (j + 1) * linearDispersion M.infrared.shell ω q /
          (1 + M.torusHistory.z (j + 1)))) := by
  intro D H full reference V R ζ g prescribed s output coeff A hstep hZ hactive
  rw [if_neg hactive, M.torusHistory_z_eq_of_causalNormalization hZ j]
  rw [M.localCorrection_symbol_of_causalStep hstep j ω q]
  simp only [neg_mul, neg_div]
  rfl

end TiltedIsing.Impl.Transfer
