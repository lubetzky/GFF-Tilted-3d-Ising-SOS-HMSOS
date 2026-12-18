-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowStagedBindersOnShortLag
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceFiniteWindowStagedCarryGuardOnShortLag
public import TiltedIsing.Impl.V2.TraceFiniteWindowStagedShortLagCap

public import TiltedIsing.Impl.RG.FiniteWindowStagedShortLagCap

import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioShortLagRobust

import TiltedIsing.Impl.RG.FiniteWindowStagedCarryGuardOnShortLag

import TiltedIsing.Impl.RG.FiniteWindowStagedInitialOnSelected

import TiltedIsing.Impl.RG.FiniteWindowStagedHigherEstimates

import TiltedIsing.Impl.RG.FiniteWindowStagedRootEstimates

import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

import Mathlib.Tactic

public section

open Filter TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Height

open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1

/-- Trace selection variant of the declaration at `FiniteWindowStagedBindersOnShortLag.lean`. -/
theorem packet9StagedTelescopeBinders_on_shortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let P := (traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
        ((64 * (1 + Real.sqrt 1000))⁻¹) (by positivity)
        (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith only [Real.sqrt_nonneg 1000])).choose.hRun.selection.P
    ∃ d > (0 : ℝ), ∀ i (u : ℝ), |u| < d →
      ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet9JointStopGuards (packet7C3SelectedChart P i) u J ∧
        Packet9JointStopVacua (packet7C3SelectedChart P i) u J ∧
        Packet9JointStopTerminalVacuum (packet7C3SelectedChart P i) u J ∧
        Packet9StagedJetEstimates (7 / 10 : ℝ) (packet7C3SelectedChart P i) u J := by
  intro P
  let I := (traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
        ((64 * (1 + Real.sqrt 1000))⁻¹) (by positivity)
        (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith only [Real.sqrt_nonneg 1000])).choose
  by_cases hne : Nonempty (I.weights.weights ×
      DressedSourceParameter I.hRun.selection.s.val I.hRun.selection.b)
  · obtain ⟨i₀⟩ := hne
    let D₀ := packet7C3SelectedChart P i₀
    obtain ⟨σ, hσ, hBall⟩ := packet9UVPhysicalBall_on_vacuumPacket P
    obtain ⟨dCarry, hdCarry, hCarry⟩ :=
      packet9StagedCarryGuard_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
    have hGuardsEx := packet9StagedSelectedGuards_of_carry P hdCarry hCarry
    have hBall0 : ∀ i,
        let D := packet7C3SelectedChart P i
        ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
          Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
            (Fin.elim0 : Fin 0 → ℤ × ℤ) σ := by
      intro i D L hPos hSide
      exact hBall i hPos hSide Fin.elim0 Fin.elim0
    have hMain := stagedBinders_of_selectedGuards P hσ hBall0 hGuardsEx
    obtain ⟨H, hH, hStaged⟩ := hMain
    have hCapEx := packet9StagedOrdinaryCap_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀ H hH.le
    obtain ⟨dCap, C, hdCap, hC, hCap⟩ := hCapEx
    obtain ⟨d, hd, hFinal⟩ := hStaged C hC dCap hdCap (by intro i u hu m J; exact hCap i u hu J)
    exact ⟨d, hd, fun i u hu m J => hFinal i u hu J⟩
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
