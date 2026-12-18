-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
import Mathlib.Tactic

/-! # The planar input bound at the vacuum degree weight -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Run the second calculus on the same matched shells, local history
and compensated initial kernel. This supplies the stronger degree weight
used in the planar vacuum density, including beyond the torus stop
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.f54VacuumInputBudget_of_causalReadouts
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (C Cvac : JetFlowConstants) (hκ : Cvac.κ = C.κ)
    (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1)
    (B r : ℝ) (hB : 1 ≤ B) (hr : 0 ≤ r) (hδ₁ : δ ≤ 1)
    (hε : 2 * B * δ ≤ Cvac.ε₀)
    (hshell : ∀ j, SourceRGShellBounds M.infrared j Cvac.κ Cvac.c₁ Cvac.cΓ
      (M.bulk.normalizedShells j))
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (M.bulk.flow.history.q j) +
      |M.bulk.flow.history.lambda (j + 1) - M.bulk.flow.history.lambda j| +
      |M.bulk.flow.history.lambda j - M.bulk.flow.lambdaLimit| ≤
        B * δ * (((2 : ℝ) ^ (-r)) ^ j))
    (hlim : |M.bulk.flow.lambdaLimit| ≤ B * δ)
    (hinit : letI := lastMode_commonF54SamplingKernel
      (M.bulk.initialInteraction.trim M.infrared.shell 0).normAt Cvac.κ Cvac.ρ
        (infraredScale M.infrared.shell 0) ≤ ENNReal.ofReal (3 * Cvac.cS * δ)) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.bulk.flow.history.lambda)
    let Z := M.bulk.referenceNormalization
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    Z = R.Z →
    M.bulk.normalizedShells = criticalCausalShells Dh full R.z R.Z false →
    M.bulk.prescribedHistory = criticalOuterHistory (sourceCriticalPrescribedHistory M.bulk.flow.history ζ) →
    (∀ j, |Z (j + 1) / Z j - 1| ≤ 2 * B * δ) →
    letI := jetF54SamplingKernel D
    let input j := (sourceRGIntegration D M.bulk.normalizedShells).flowInput D.shell
      M.bulk.prescribedHistory M.bulk.initialInteraction j
    let K := 3 * Cvac.cS + Cvac.C₁ * (Cvac.CLoc * (2 * B)) ^ 2 + Cvac.CLoc * (2 * B)
    ∀ j, (input j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (infraredScale D.shell j) ≤ ENNReal.ofReal (K * δ) := by
  intro D Dh full R Z ζ hZ hg hA hratio input K j
  letI := jetF54SamplingKernel D
  have h :=
    (M.f54IncomingChart_of_planarCausalReadouts Cvac hcalc Γ phase hphase j B r hB hr hδ₁ hε
      hshell hflow hlim hinit hZ hg hA (fun i _ => hratio i)).2 j (Nat.le_succ _)
  refine le_trans ?_ h.1
  rw [hκ]
  unfold JetKernel.normAt
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_right ?_ bot_le
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by norm_num) (zero_le_one.trans C.rho_ge_one)) hρ _)
    (Real.rpow_nonneg (div_pos D.shell.dStar.property (by positivity)).le _)

end TiltedIsing.Impl.Transfer
