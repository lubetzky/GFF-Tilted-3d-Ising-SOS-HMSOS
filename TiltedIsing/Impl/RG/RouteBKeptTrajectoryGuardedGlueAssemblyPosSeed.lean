-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputsWithGuardsPosSeed
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueAssembly

public section

open Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.RG.Packet3

/-- The final inputs give physical glue on their kept trajectory, with the same window guards. -/
theorem routeB_keptGlueWithGuardsOn_of_finalInputsPosSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (κ κ' ρ B : ℝ) (hCut : P267RatioCutoffPassage P d Z)
    (hB : (routeB_keptCoupledScalarExit_of_windowGuards_posSeed P).choose ≤ B)
    (hρ : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ)
    (hWindows : RouteBKeptScalarWindowGuardsOn P d)
    (hFinal : RouteBKeptPhysicalLogOrdersWithFinalInputsOn P d Z κ κ' ρ B) :
    RouteBKeptPhysicalGlueWithGuardsOnPosSeed P d Z κ κ' ρ B := by
  intro i g hg cap hcap D
  obtain ⟨T,hSeed,hMarked,hGlue⟩ := routeB_keptGlueOn_of_finalInputs P d Z κ κ' ρ B hFinal i g hg cap hcap
  obtain ⟨hRatio,hReg⟩ := hWindows i g hg
  exact ⟨T,hSeed,hMarked,hB,hρ,hRatio,hCut i g hg,hReg,hGlue⟩

/-- The four inputs give guarded kept glue and the period ratio passage on one
ShortLag member and disc. -/
theorem routeB_keptGlueWithGuards_onShortLag_of_approvedInputsPosSeed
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
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalGlueWithGuardsOnPosSeed sel.P d Z κ κ' ρ B := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d,hd,Z,hPeriod,κ,κ',ρ,B,hCut,hB,hρ,hWindows,hFinal⟩ :=
    routeB_keptTrajectory_withFinalInputsAndWindowGuards_on_shortLagPosSeed hBulk hL hksw hPrinted F hF D₀
  exact ⟨d,hd,Z,hPeriod,κ,κ',ρ,B,
    routeB_keptGlueWithGuardsOn_of_finalInputsPosSeed sel.P d Z κ κ' ρ B hCut hB hρ hWindows hFinal⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
