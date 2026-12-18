-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.SelectedShortLagOccurrenceFromRatioBall
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrenceOnSelected

public import TiltedIsing.Impl.RG.SelectedShortLagSharedRecurrencePassages

import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling

import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits

public section

open scoped NNReal SchwartzMap

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- Trace selection variant of the declaration at `SelectedShortLagOccurrenceFromRatioBall.lean`. -/
theorem packet8_selectedShortLagFamily_p267SharedRecurrence_of_physicalBall_and_ratioBall_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64*(1+Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) := traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
      let sel := (hSelected F hF).choose.hRun.selection
      (∃ R : ℝ≥0, 0 < R ∧ ∀ i : _ × DressedSourceParameter sel.s.val sel.b,
        let D := packet7C3SelectedChart sel.P i
        ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L → ∀ {n : ℕ}
          (ω : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L ω p R) →
      (∃ d > (0 : ℝ), ∃ Z,
        P267RatioCutoffPassage sel.P d Z ∧ P267RatioPeriodPassage sel.P d Z ∧
        (∀ i (g : ℝ), |g| < d → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart sel.P i) (g : ℂ) j‖ ≤ 1/201) ∧
        ∀ i (g : ℝ), |g| < d →
          ∀ (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ), Packet9FourierSupportedIn r J →
            ∀ j, ∃ δ C, Packet9SignedShellUniformRatioBall (packet7C3SelectedChart sel.P i) g J j δ C) →
      P267SharedRecurrence sel.P := by
  intro ε hε hsmall hSelected F hF D₀ sel hUV hRatios
  let P := sel.P
  obtain ⟨R,hR,hBall⟩ := hUV
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hRatioBall⟩ := hRatios
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    (hSelected F hF).choose.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨d,hd,hdZ',hOcc⟩ := selectedP267OccurrencePassage_of_flatBeta_and_ratioBall P D₀
    ε C r dZ hε hsmall hC hr hdZ hFlat Z hCut hPeriod hNative hR hBall hRatioBall 1
  obtain ⟨dS,hdS,hS⟩ := selectedStagedStoppedLevelOrders_of_flatBeta P D₀ C r hC hr hFlat
  exact p267SharedRecurrence_of_stoppedOrders_and_passages P (min d dS) 1 (lt_min hd hdS) one_pos Z
    (fun i g hg => hS i g (hg.trans_le (min_le_right ..)))
    (fun i g hg => hCut i g (hg.trans_le ((min_le_left ..).trans hdZ')))
    (fun i g hg => hPeriod i g (hg.trans_le ((min_le_left ..).trans hdZ')))
    (fun i g hg => hOcc i g (hg.trans_le (min_le_left ..)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
