-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling
public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap
import Mathlib.Tactic

/-! # The carry guard on the canonical ShortLag member, from flat beta 

The carry guard `‖z_{j+1}‖ ≤ 1/201` for every `j < jointStop` (`Packet9StagedCarryGuard`,
`FiniteWindowStagedSelectedGuards`) is a consequence of the stopped level orders of the
constant-trial flat-beta estimate: `selectedStagedStoppedLevelOrders_of_flatBeta` gives
`Step w g j` for every `j < jointStop w`, and `finiteWindow_kineticSuccessor_of_p267Step`
reads off the carry. No occurrence passage and no `SharedRecurrence` enter (the latter would be
circular). The flat-beta estimate itself is `packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling`
(the GMT17 input, `GMT17Proposition10Input`), applicable because the canonical ShortLag selection lies
below its scale ceiling (`packet10_selectedShortLagFamily_scale_le_flatBetaCap`).

-/

public section

open Filter
open scoped Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1

/-- **The carry guard from the flat-beta estimate** (PROVEN UNDER FURTHER ASSUMPTIONS: the
constant-trial beta estimate `hFlat`).  On one real coupling disc, eventually in the torus size and
the cutoff, `‖z_{j+1}‖ ≤ 1/201` for every `j < jointStop`. -/
theorem packet9StagedCarryGuard_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat * ‖a‖ ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) :
    ∃ d > (0 : ℝ), Packet9StagedCarryGuard P d := by
  obtain ⟨d, hd, H⟩ :=
    selectedStagedStoppedLevelOrders_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  refine ⟨d, hd, fun i g hg => ?_⟩
  filter_upwards [H i g hg] with L hL hpos
  filter_upwards [hL hpos] with M hM j hj
  exact (finiteWindow_kineticSuccessor_of_p267Step (hM j hj)).2.1

/-- **The carry guard on the canonical ShortLag member** (PROVEN UNDER FURTHER ASSUMPTIONS: the four
inputs `hBulk`, `hL`, `hksw`, `hPrinted`). The flat-beta estimate comes from
`packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling` (the GMT17 input) at the selection, whose scale lies
below the ceiling by `packet10_selectedShortLagFamily_scale_le_flatBetaCap`. -/
theorem packet9StagedCarryGuard_on_shortLag
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), Packet9StagedCarryGuard sel.P d := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r, C, hr, hC, hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  exact packet9StagedCarryGuard_of_flatBeta sel.P D₀ C r hC hr hFlat

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
