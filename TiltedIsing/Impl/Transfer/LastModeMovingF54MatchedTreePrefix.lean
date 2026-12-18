-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
public import TiltedIsing.Impl.Transfer.LastModeMovingFullChartReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUniformF54Budget
public import TiltedIsing.Impl.Transfer.LastModeMatchedCausalNormalization
import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness
import TiltedIsing.Impl.RG.ReferencePlanarSignedTreeFlow
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Uniform prefix readouts from the matched member's signed tree expansion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ContDiff ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The matched member's signed tree expansion gives the outgoing jets
of its recursion at all scales. The common radius for history
smallness depends on the shell constants and is chosen before the stopping
index. Both readouts use the same sampled successor
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.f54OutputReadouts_of_smallHistory
    (C : JetFlowConstants) :
    ∃ r > 0, ∀ {β dβ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk dβ) (_W₀ : RenormalizedQuasiparticleInteraction)
      (H : JetKernelPrescribedHistory) (J : ℕ) (ε δ : ℝ),
    let D := M.infrared
    let V := M.bulk.initialInteraction
    let P := M.bulk.prescribedHistory
    let g := M.bulk.normalizedShells
    let s := infraredScale D.shell
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C → P = criticalOuterHistory H →
    0 ≤ δ → δ ≤ ε → ε ≤ r →
    (∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
    (∀ j ≤ J, ‖P.normalization j - 1‖ ≤ ε) →
    (∀ j ≤ J, ((P.localCoefficients j).magnitude : ℝ) ≤ ε) →
    V.FiniteAt C.κ C.ρ (s 0) →
    (V.trim D.shell 0).normAt C.κ C.ρ (s 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    ∀ j < J, (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory H) V (j + 1)).localReadout
      (infraredScale (criticalHalfCutoff D).shell (j + 1)) =
      (G.flowOutput D.shell P V j).localReadout (infraredScale (criticalHalfCutoff D).shell (j + 1)) := by
  obtain ⟨r, hr, _, _⟩ := referencePlanar_preabsorption_smallness C
  refine ⟨r, hr, ?_⟩
  intro β dβ w Dk M W₀ H J ε δ D V P g s G hcalc hP hδ hδε hε hShell hnorm hloc hV hI j hj
  rw [← hP] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- At the positive physical stop the signed beta-tree readout compares
the causal and outputs on the exact matched covariance and prescribed
history. The local smallness threshold is chosen before both the torus
and the stop (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54CausalReadouts_at_positiveStop_of_historyBounds
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ ε₀ > 0, ∀ {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ) (W : RenormalizedQuasiparticleInteraction)
      (H lo B decay : ℝ) (hB : 1 ≤ B) (hdecay : 0 ≤ decay) (hsmall : 2 * B * δ ≤ ε₀),
      LastModeF54ShellBudgetAt M H lo C →
      (∀ j, criticalFlowQuadraticCoefficientNorm (M.bulk.flow.history.q j) +
        |M.bulk.flow.history.lambda (j + 1) - M.bulk.flow.history.lambda j| +
        |M.bulk.flow.history.lambda j - M.bulk.flow.lambdaLimit| ≤
          B * δ * (((2 : ℝ) ^ (-decay)) ^ j)) →
      |M.bulk.flow.lambdaLimit| ≤ B * δ →
      (∀ j, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ 2 * B * δ) →
      let D := M.infrared
      let Dh := criticalHalfCutoff D
      let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
      let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
      let F := M.bulk.flow.history
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D F.lambda)
      let Z := M.bulk.referenceNormalization
      let g := criticalCausalShells Dh full R.z R.Z false
      let P := sourceCriticalPrescribedHistory F (fun j => 1 + (R.z (j + 1) : ℂ))
      let V := M.bulk.initialInteraction
      Z = R.Z → M.bulk.normalizedShells = g →
      M.bulk.prescribedHistory = criticalOuterHistory P →
      V.FiniteAt C.κ C.ρ (infraredScale D.shell 0) →
      (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt C.κ C.ρ
        (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      let J := (S.withPositiveScale M).J + 1
      letI := jetF54SamplingKernel D
      let G := sourceRGIntegration D M.bulk.normalizedShells
      ∀ j < J, (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) V (j + 1)).localReadout
        (infraredScale Dh.shell (j + 1)) =
        (G.flowOutput D.shell M.bulk.prescribedHistory V j).localReadout
          (infraredScale Dh.shell (j + 1)) := by
  obtain ⟨ε₀, hε, hread⟩ := LastModeMatchedDispersion.f54OutputReadouts_of_smallHistory C
  refine ⟨ε₀, hε, ?_⟩
  intro β δ w Dk M W H lo B decay hB hdecay hsmall hbudget hflow hlim hratio
    D Dh full reference F R Z g P V hZ hg hP hV hVtrim T y S J G
  letI := jetF54SamplingKernel D
  have hδ : 0 ≤ δ := M.decay_eq ▸ M.bulk.dBeta_pos.le
  have hδε : δ ≤ 2 * B * δ := by nlinarith only [mul_nonneg (show 0 ≤ 2 * B - 1 by linarith) hδ]
  have htied := M.f54Shells_eq_of_causalReadouts hZ hg hP
  have hShell (j : ℕ) (_ : j ≤ J) :
      SourceRGShellBounds D j C.κ C.c₁ C.cΓ (M.bulk.normalizedShells j) := by
    rw [htied.1]
    exact hbudget.1 j
  have hnorm (j : ℕ) (_ : j ≤ J) : ‖M.bulk.prescribedHistory.normalization j - 1‖ ≤ 2 * B * δ := by
    rw [htied.2, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hratio j
  have hlocal (j : ℕ) (_ : j ≤ J) : ((M.bulk.prescribedHistory.localCoefficients j).magnitude : ℝ) ≤
      2 * B * δ := by
    rw [hP]
    exact M.outerHistory_magnitude_le_of_flowBounds B decay (zero_le_one.trans hB) hdecay
      hflow hlim (fun j => 1 + (R.z (j + 1) : ℂ)) j
  have htrim : (V.trim D.shell 0).normAt C.κ C.ρ (infraredScale D.shell 0) ≤
      ENNReal.ofReal (3 * C.cS * δ) := by
    rw [← lastMode_commonF54Trim_eq_on_chart V D 0]
    exact hVtrim
  intro j hj
  rw [← hg]
  exact hread M W P J (2 * B * δ) δ hcalc hP hδ hδε hsmall hShell hnorm hlocal hV htrim j hj

set_option backward.isDefEq.respectTransparency false in
/-- Run the planar estimate and identify its outgoing readouts on the
same causal history through the positive physical stop. The history
smallness and the normalization ratios come from the common matched-flow
constants (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54CausalPrefix_of_uniformMatchedBounds
    (MP : CoefficientRgMatchedFlowParameters) (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ ε₀ > 0, ∀ {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ)
      (W : RenormalizedQuasiparticleInteraction) (H lo : ℝ),
      LastModeF54ShellBudgetAt M H lo C →
      M.bulk.FlowIsCausal → M.bulk.UniformBounds MP.C MP.rDecay →
      δ ≤ 1 → 2 * max 1 MP.C * δ ≤ ε₀ →
      let D := M.infrared
      let V := M.bulk.initialInteraction
      V.FiniteAt C.κ C.ρ (infraredScale D.shell 0) →
      (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt C.κ C.ρ
        (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      let J := (S.withPositiveScale M).J + 1
      let g := M.bulk.normalizedShells
      let P := M.bulk.prescribedHistory
      let Dh := criticalHalfCutoff D
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.bulk.flow.history.lambda)
      let Pₕ := sourceCriticalPrescribedHistory M.bulk.flow.history (fun j => 1 + (R.z (j + 1) : ℂ))
      letI := jetF54SamplingKernel D
      let G := sourceRGIntegration D g
      JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell P V J (2 * max 1 MP.C * δ) δ ∧
      ∀ j < J, (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory Pₕ) V (j + 1)).localReadout
        (infraredScale Dh.shell (j + 1)) =
        (G.flowOutput D.shell P V j).localReadout (infraredScale Dh.shell (j + 1)) := by
  obtain ⟨r, hr, hread⟩ := lastMode_f54CausalReadouts_at_positiveStop_of_historyBounds C hcalc
  refine ⟨min r C.ε₀, lt_min hr C.epsilon_pos, ?_⟩
  intro β δ w Dk M W H lo hbudget hcausal hbounds hδ₁ hsmall D V hV htrim T y S J g P Dh R Pₕ G
  let B := max 1 MP.C
  have hB : 1 ≤ B := le_max_left _ _
  have hC : MP.C ≤ B := le_max_right _ _
  have hδ : 0 ≤ δ := M.decay_eq ▸ M.bulk.dBeta_pos.le
  obtain ⟨_, _, _, hZ, hg, hP, _⟩ := M.causalReadouts_of_flowIsCausal hcausal
  obtain ⟨_, hhist, hlim, hratio⟩ := hbounds
  simp only [M.decay_eq] at hhist hlim hratio
  have hhist' (j : ℕ) : _ ≤ B * δ * (((2 : ℝ) ^ (-MP.rDecay)) ^ j) :=
    (hhist j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hδ) (by positivity))
  have hlim' := hlim.trans (mul_le_mul_of_nonneg_right hC hδ)
  have hratio' (j : ℕ) :
      |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤
        2 * B * δ := by
    refine (hratio j).trans ?_
    calc
      MP.C * δ ^ 2 ≤ B * δ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg δ)
      _ ≤ B * δ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ₁)])
        (zero_le_one.trans hB)
      _ ≤ 2 * B * δ := by nlinarith [mul_nonneg (zero_le_one.trans hB) hδ]
  have htied := M.f54Shells_eq_of_causalReadouts hZ hg hP
  have hshell (j : ℕ) (_ : j ≤ J) : SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j) := by
    change SourceRGShellBounds D j C.κ C.c₁ C.cΓ (M.bulk.normalizedShells j)
    rw [htied.1]
    exact hbudget.1 j
  have hζ (j : ℕ) (_ : j ≤ J) : ‖P.normalization j - 1‖ ≤ 2 * B * δ := by
    change ‖M.bulk.prescribedHistory.normalization j - 1‖ ≤ _
    rw [htied.2, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hratio' j
  have hlocal (j : ℕ) (_ : j ≤ J) : ((P.localCoefficients j).magnitude : ℝ) ≤ 2 * B * δ := by
    change ((M.bulk.prescribedHistory.localCoefficients j).magnitude : ℝ) ≤ _
    rw [hP]
    exact M.outerHistory_magnitude_le_of_flowBounds B MP.rDecay (zero_le_one.trans hB)
      MP.rDecay_pos.le hhist' hlim' (fun j => 1 + (R.z (j + 1) : ℂ)) j
  have hδB : δ ≤ 2 * B * δ :=
    (one_mul δ).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) hδ)
  refine ⟨lastMode_chartwiseF54Flow_of_initialAndShellBounds C hcalc D g P V J _ δ hδ hδB
    (hsmall.trans (min_le_right _ _)) hshell hζ hlocal htrim, ?_⟩
  intro j hj
  have he := hread M W H lo B MP.rDecay hB MP.rDecay_pos.le
    (hsmall.trans (min_le_left _ _)) hbudget hhist' hlim' hratio' hZ hg hP hV htrim S j hj
  rw [← hg] at he
  exact he

end TiltedIsing.Impl.Transfer
