-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceSelectedFiniteWindowNativeRatioPassages
public import TiltedIsing.Impl.V2.TraceFiniteWindowSignedShellRatioShortLagRobust
public import TiltedIsing.Impl.V2.TraceFiniteWindowStagedCarryGuardOnShortLag
public import TiltedIsing.Impl.V2.TraceFiniteWindowStagedShortLagCap

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioShortLagRobust

public import TiltedIsing.Impl.RG.FiniteWindowStagedCarryGuardOnShortLag

public import TiltedIsing.Impl.RG.FiniteWindowTransportedPlaneLimits

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRatioPassages

import Mathlib.Tactic

public section

open Filter

open scoped ENNReal NNReal SchwartzMap Topology

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1 GMT20Parameters

/-- Trace selection variant of the declaration at `FiniteWindowSignedShellRatioTransportedFromPassages.lean`. -/
theorem packet9StagedTransportedShellLimits_on_shortLag_of_ratioPassages_forTrace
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
    (∃ d > (0 : ℝ), Packet9StagedCarryGuard sel.P d) →
    ∃ d > (0 : ℝ), ∀ i (u : ℝ), |u| < d →
      ∀ c : Fin 3 → Bool → ℂ,
        (∀ m : ℕ, 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₁ : ℕ+,
          ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ k : ℕ+, k₁ ≤ k →
              Packet9PlaneShellLimits (packet7C3SelectedChart sel.P i) u
                (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
        Packet9StagedTransportedShellLimits (packet7C3SelectedChart sel.P i) u c := by
  intro ε hε hsmall hSelected F hF D₀ sel hCarry
  exact packet9StagedTransportedShellLimits_on_shortLag_of_carryGuard_forTrace hBulk hL hksw hPrinted F hF D₀
    (packet8_selectedShortLagFamily_ratioPassages_forTrace hBulk hL hksw hPrinted F hF D₀) hCarry

/-- Trace selection variant of the declaration at `FiniteWindowSignedShellRatioTransportedFromPassages.lean`. -/
theorem packet9StagedTransportedShellLimits_on_shortLag_of_planeLimits_forTrace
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
    ∃ d > (0 : ℝ), ∀ i (u : ℝ), |u| < d →
      ∀ c : Fin 3 → Bool → ℂ,
        Packet9TransportedPlaneShellLimits (packet7C3SelectedChart sel.P i) u c →
        Packet9StagedTransportedShellLimits (packet7C3SelectedChart sel.P i) u c := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d, hd, h⟩ := packet9StagedTransportedShellLimits_on_shortLag_of_ratioPassages_forTrace hBulk hL hksw
    hPrinted F hF D₀ (packet9StagedCarryGuard_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀)
  exact ⟨d, hd, fun i u hu c hPlane => h i u hu c hPlane⟩

/-- Trace selection variant of the declaration at `FiniteWindowSignedShellRatioTransportedFromPassages.lean`. -/
theorem packet9RatioPassagesShellBallAndUV_on_shortLag_forTrace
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
    ∃ d > (0 : ℝ), ∃ Z,
      P267RatioCutoffPassage sel.P d Z ∧ P267RatioPeriodPassage sel.P d Z ∧
      (∀ i (u : ℝ), |u| < d → ∀ j,
        ‖nativeStepRatio (packet7C3SelectedChart sel.P i) (u : ℂ) j‖ ≤ 1 / 201) ∧
      ∀ i (u : ℝ), |u| < d →
        ∀ {m : ℕ}, 0 < m → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
          Packet9FourierSupportedIn r J →
          let D := packet7C3SelectedChart sel.P i
          (∀ j, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D u J j δ B) ∧
          (Packet9PlaneShellLimits D u J → ∀ j, ViaUVEventually
            (fun L h M => gmt20MixedDerivative
              (shell ⟨D, L, h, M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) j))
            (packet9PlaneShell D u J j)) := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨σ, hσ, hBall⟩ := packet9UVPhysicalBall_on_vacuumPacket sel.P
  obtain ⟨dCarry, hdCarry, hCarry⟩ :=
    packet9StagedCarryGuard_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  obtain ⟨dNative, hdNative, hNative⟩ :=
    packet8_selectedShortLagFamily_nativeRatio_strict_robust_forTrace hBulk hL hksw hPrinted F hF
  exact packet9SelectedRatioPassagesShellBallAndUV_of_allPrefixes sel.P hσ
    ⟨dNative, hdNative, fun i u hu _ l => hNative i u hu l⟩ hBall
    (packet8_selectedShortLagFamily_ratioPassages_forTrace hBulk hL hksw hPrinted F hF D₀)
    (packet9StagedSelectedGuards_of_carry sel.P hdCarry hCarry)
    (packet9StagedOrdinaryCap_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
