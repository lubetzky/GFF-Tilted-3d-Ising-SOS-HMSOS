-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRatioPassages
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPeriodInduction

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedSeed

import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedPeriodStep

import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling

import TiltedIsing.Impl.Reference.SelectedReceivingVacua

import all TiltedIsing.Impl.Reference.SelectedUVStart

import all TiltedIsing.Impl.Reference.FreeRun

import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear

import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectedSeedPeriod

import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioRealPeriod

import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff

import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification

public section

open Filter MeasureTheory Set

open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51

open FiniteWindow.TwoRun.PlaneContract Packet7R1

/-- Trace selection variant of the declaration at `SelectedFiniteWindowNativeRatioPassages.lean`. -/
theorem packet8_selectedShortLagFamily_ratioPassages_forTrace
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
      let P := (hSelected F hF).choose.hRun.selection.P
      ∃ d > 0, ∃ Z, P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z := by
  intro ε hε hsmall hSelected F hF D₀ P
  let I := (hSelected F hF).choose
  let sel := I.hRun.selection
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  have hVacCap := (hSelected F hF).choose_spec.2.2.2.1
  obtain ⟨d,hd,HV⟩ := (selectedNativeReceivingVacua_of_proposition10
    I.hRun.support.val I.hRun.support.property hPrinted).choose_spec.2 sel.P hVacCap
  exact selectedP267RatioPassages_of_flatBeta_and_nativeVacua P D₀ C r d hC hr hd hFlat
    (fun i g hg => by
      have hMem : g ∈ Metric.ball (0 : ℂ) d := by simpa only [Metric.mem_ball,dist_zero_right] using hg
      exact ⟨fun j => (HV i).1 g hMem j,fun j => ((HV i).2 j).mono fun L h => h g hMem⟩)

end TiltedIsing.Impl.RG.Weak51
