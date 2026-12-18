-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCenteredOperatorReserve
import TiltedIsing.Impl.RG.BulkFirstStepRates
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization

/-! # Exact counted shell operators on a selected native trajectory -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Packet3
open scoped ENNReal

/-- Use the selected temperature amplitude to price the signed operators on
the actual causal endpoint. The incoming ordinary norm and the counted
shell geometry are at the same spatial and degree weights. -/
theorem Packet8CenteredOperatorReserve.operatorsAlong_of_exactScale
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support cap κCap : P188.Pos}
    (R : Packet8CenteredOperatorReserve support cap κCap)
    {P : P188.Selection F W support} (hScale : P.s.val ≤ cap.val)
    {C : JetFlowConstants} {B M K cPlanar Cp : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hPlanar : 0 < cPlanar) (hCp : 0 < Cp)
    (hGram : 50 * Real.sqrt cPlanar ≤ C.ρ) (hκ : R.κ.val ≤ C.κ)
    (hDegree : R.degreeFloor.val ≤ C.ρ)
    (hCaps : P188.Along P fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hExact : P188.Along P fun d T =>
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
        O.initialInteraction = T.compensated ∧ O.FlowIsCausal ∧
        O.UniformBounds B criticalHistoryExponent ∧ O.dBeta = d ∧ T.history = O.flow.history) :
    ∃ Cstep ≥ 1, P188.Along P fun d T =>
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
        O.initialInteraction = T.compensated ∧ O.FlowIsCausal ∧ T.history = O.flow.history ∧
        O.dBeta = d ∧ O.toProduction.HasCausalNormalization B ∧ B * d ^ 2 ≤ 1 / 32 ∧
        ∀ j, Nonempty (HmsosSampledOneSourceShellOperators T.native O.toProduction R.κ.val C.ρ Cstep j) := by
  obtain ⟨Cstep, hCstep, hSolve⟩ := R.operators C.ρ hDegree hM.le
  have hFlow : Packet8SelectedCausalFlowCapsAlong P :=
    ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hCaps⟩
  let d β := coefficientRgMovingScale P.B.val P.q.val β
  have hd : Tendsto d atTop (nhds 0) :=
    firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property
  have hd₂ : Tendsto (fun β => B * (d β) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hd.pow 2).const_mul B
  have hsmall : Tendsto (fun β => max R.C R.c₁ / R.cΓ * (M * d β)) atTop (nhds 0) := by
    simpa only [mul_zero] using (hd.const_mul M).const_mul (max R.C R.c₁ / R.cΓ)
  refine ⟨Cstep, hCstep, ?_⟩
  filter_upwards [hCaps, hExact, R.shells P hScale hFlow,
    hd₂.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32),
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with β hCaps hExact hShell hCold hBudget
  intro hb ξ i sites
  let T := P188.run P β hb ξ i sites
  obtain ⟨κFlow, ρFlow, O, hInitial, hCausal, hUniform, hAmplitude, hHistory⟩ :=
    hExact hb ξ i sites
  obtain ⟨hInv, hForward, hCut, hRows⟩ := hShell hb ξ i sites
  have hCausal' : O.toProduction.FlowIsCausal := hCausal
  have hNorm := O.toProduction.hasCausalNormalization_of_flowIsCausal hCausal hUniform
  have hAmplitude' : O.toProduction.dBeta = d β := hAmplitude
  have hShellEq : O.normalizedShells = T.shells := by
    obtain ⟨_, _, _, _, _, hHist, _, _, hShells, _, _⟩ := hCausal
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hHist]
    exact hShells
  have hPrescription : O.prescribedHistory = T.prescription := by
    obtain ⟨_, _, _, _, _, hHist, _, _, _, hPres, _⟩ := hCausal
    unfold Packet8NativeTrajectoryAt.prescription Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hHist]
    exact hPres
  obtain ⟨_, _, _, _, _, _, hOrdinary⟩ := (hCaps hb ξ i sites).2
  have hEndpoint j :
      let s := infraredScale T.native.shell j
      let V := sourceRGSourceFreeInput T.native O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt R.κ.val C.ρ s ∧ (V.normAt R.κ.val C.ρ s).toReal ≤ M * O.dBeta := by
    intro s V
    change V.normAt R.κ.val C.ρ s < ⊤ ∧ _
    dsimp only [V]
    rw [hShellEq, hPrescription, hInitial, hAmplitude]
    have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
    let bulk := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    have hRaw := (bulk.normAt_le_of_spatialWeight_le (ρ := C.ρ) hs.le hκ).trans (hOrdinary j).2
    have hnonneg : 0 ≤ M * d β :=
      mul_nonneg hM.le (by rw [← hAmplitude']; exact O.toProduction.dBeta_pos.le)
    exact ⟨hRaw.trans_lt ENNReal.ofReal_lt_top,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hnonneg)⟩
  refine ⟨κFlow, ρFlow, O, hInitial, hCausal, hHistory, hAmplitude, hNorm, hCold, ?_⟩
  apply hSolve T.native hForward hInv hCut O.toProduction hCausal' hNorm
    (hAmplitude'.symm ▸ hCold) (hAmplitude'.symm ▸ hBudget)
  · intro j
    change SourceRGShellBounds T.native j R.κ.val R.c₁ R.cΓ (O.normalizedShells j)
    rw [hShellEq]
    exact (hRows j).1
  · intro j
    change HmsosSampledCenteredSourceShell T.native j
      (sourceRGShellPairing T.native (O.normalizedShells j)) R.κ.val R.c₁ R.cΓ R.C (max 1 (4 * R.I))
    rw [hShellEq]
    exact Classical.choice (hRows j).2
  · exact hEndpoint

end TiltedIsing.Impl.RG.Weak51
