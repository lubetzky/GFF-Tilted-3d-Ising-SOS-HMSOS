-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioShortLagRobust
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceFiniteWindowStagedShortLagCap

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedLimits

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioStrictMargin

public import TiltedIsing.Impl.RG.FiniteWindowStagedShortLagCap

import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound

import TiltedIsing.Impl.RG.UVPhysicalCompactBall

import TiltedIsing.Impl.Reference.W4UniformChartBounds

import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

import Mathlib.Tactic

public section

open Filter

open scoped ENNReal NNReal SchwartzMap Topology

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1

/-- Trace selection variant of the declaration at `FiniteWindowSignedShellRatioShortLagRobust.lean`. -/
theorem packet8_selectedShortLagFamily_nativeRatio_strict_robust_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), ∀ i (g : ℝ), |g| < d →
      ∀ j : ℕ, ‖nativeStepRatio (packet7C3SelectedChart sel.P i) (g : ℂ) j‖ < 1 / 201 := by
  intro ε hε hsmall hSelected F hF sel
  have hSpec := (hSelected F hF).choose_spec
  have h19 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCap : sel.s.val ≤ (selectedNativeAllDepthComparison_of_proposition10
      (hSelected F hF).choose.hRun.support.val (hSelected F hF).choose.hRun.support.property
      hPrinted).choose := by
    first
    | exact h19
    | exact h19.1
  obtain ⟨d, hd, h⟩ := selectedNativeRatio_strict_prefix_of_comparisonCap
    (hSelected F hF).choose.hRun.support.val (hSelected F hF).choose.hRun.support.property
    hPrinted sel.P hCap
  exact ⟨d, hd, fun i g hg j => h i g hg j ⟨j, Nat.lt_succ_self j⟩⟩

/-- Trace selection variant of the declaration at `FiniteWindowSignedShellRatioShortLagRobust.lean`. -/
theorem packet9StagedTransportedShellLimits_on_shortLag_of_carryGuard_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
    let sel := (hSelected F hF).choose.hRun.selection
    (∃ d > (0 : ℝ), ∃ Z,
      P267RatioCutoffPassage sel.P d Z ∧ P267RatioPeriodPassage sel.P d Z) →
    (∃ d > (0 : ℝ), Packet9StagedCarryGuard sel.P d) →
    ∃ d > (0 : ℝ), ∀ i (u : ℝ), |u| < d →
      ∀ c : Fin 3 → Bool → ℂ,
        (∀ m : ℕ, 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₁ : ℕ+,
          ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ k : ℕ+, k₁ ≤ k →
              Packet9PlaneShellLimits (packet7C3SelectedChart sel.P i) u
                (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
        Packet9StagedTransportedShellLimits (packet7C3SelectedChart sel.P i) u c := by
  intro ε hε hsmall hSelected F hF D₀ sel hRatio hCarry
  obtain ⟨σ, hσ, hBall⟩ := packet9UVPhysicalBall_on_vacuumPacket sel.P
  obtain ⟨d₁, hd₁, hcarry⟩ := hCarry
  exact packet9StagedTransportedShellLimits_of_cutoffSeed_allPrefixes sel.P hσ
    (by
      obtain ⟨d, hd, h⟩ := packet8_selectedShortLagFamily_nativeRatio_strict_robust_forTrace hBulk hL hksw
        hPrinted F hF
      exact ⟨d, hd, fun i g hg j l => h i g hg l⟩) hBall hRatio
    (packet9StagedSelectedGuards_of_carry sel.P hd₁ hcarry) (fun H hH =>
      packet9StagedOrdinaryCap_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀ H hH)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
