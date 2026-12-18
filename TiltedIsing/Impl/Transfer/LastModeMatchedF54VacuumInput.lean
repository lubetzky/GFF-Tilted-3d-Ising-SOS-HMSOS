-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54VacuumInputBudget
import TiltedIsing.Impl.Transfer.LastModeMatchedCausalNormalization
import Mathlib.Tactic

/-! # Vacuum degree reserve along the same causal history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The larger vacuum degree weight controls the inputs of the original
causal history through any finite prefix. Only the planar shell bounds are
needed at that weight. The degree reserve is evaluated on the same
normalized multipliers and compensated interaction as the winding estimate
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.f54VacuumInput_of_uniformMatchedBounds
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (MP : CoefficientRgMatchedFlowParameters) (C Cvac : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
    (hcausal : M.bulk.FlowIsCausal) (hbounds : M.bulk.UniformBounds MP.C MP.rDecay)
    (hδ₁ : δ ≤ 1) (hε : 2 * max 1 MP.C * δ ≤ Cvac.ε₀)
    (hshell : ∀ j, SourceRGShellBounds M.infrared j Cvac.κ Cvac.c₁ Cvac.cΓ
      (M.bulk.normalizedShells j))
    (htrim : (@JetKernel.trim lastMode_commonF54SamplingKernel _ M.bulk.initialInteraction
      M.infrared.shell 0).normAt Cvac.κ Cvac.ρ (infraredScale M.infrared.shell 0) ≤
      ENNReal.ofReal (3 * Cvac.cS * δ)) :
    let D := M.infrared
    letI := jetF54SamplingKernel D
    let P := M.bulk.prescribedHistory
    let V := M.bulk.initialInteraction
    let g := M.bulk.normalizedShells
    let G := sourceRGIntegration D g
    let s := infraredScale D.shell
    let K := 3 * Cvac.cS + Cvac.C₁ * (Cvac.CLoc * (2 * max 1 MP.C)) ^ 2 +
      Cvac.CLoc * (2 * max 1 MP.C)
    ∀ j, (G.flowInput D.shell P V j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (s j) ≤
      ENNReal.ofReal (K * δ) := by
  intro D P V g G s K
  let B := max 1 MP.C
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hC : MP.C ≤ B := le_max_right _ _
  have hδ : 0 ≤ δ := M.decay_eq ▸ M.bulk.dBeta_pos.le
  obtain ⟨_, _, _, hZ, hg, hP, _⟩ := M.causalReadouts_of_flowIsCausal hcausal
  obtain ⟨_, hhist, hlim, hratio⟩ := hbounds
  simp only [M.decay_eq] at hhist hlim hratio
  have hhist' (j : ℕ) : _ ≤ B * δ * (((2 : ℝ) ^ (-MP.rDecay)) ^ j) :=
    (hhist j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hδ) (by positivity))
  have hlim' := hlim.trans (mul_le_mul_of_nonneg_right hC hδ)
  have hnormal (j : ℕ) :
      |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤
        2 * B * δ := by
    refine (hratio j).trans ?_
    have hsq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
    calc
      MP.C * δ ^ 2 ≤ B * δ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ ≤ B * δ := mul_le_mul_of_nonneg_left hsq hB₀
      _ ≤ 2 * B * δ := by nlinarith only [mul_nonneg hB₀ hδ]
  exact M.f54VacuumInputBudget_of_causalReadouts C Cvac hκ hρ hcalc Γ phase hphase
    B MP.rDecay hB MP.rDecay_pos.le hδ₁ hε hshell hhist' hlim' htrim hZ hg hP hnormal

end TiltedIsing.Impl.Transfer
