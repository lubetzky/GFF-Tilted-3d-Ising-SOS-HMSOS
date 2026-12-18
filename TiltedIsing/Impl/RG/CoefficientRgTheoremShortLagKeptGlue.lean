-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagApprovedInputs
public import TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCert
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryGuardedGluePosSeed
import TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCertProof
import TiltedIsing.Impl.RG.RouteBKeptTrajectoryGuardedGlueAssemblyPosSeed
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryCoupledExchangedSums
import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAnnularOrders
import TiltedIsing.Impl.RG.RouteBReferenceSelectedContactsWiring

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers FiniteWindow.TwoRun PlaneContract Packet3
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

/-- Close the compact member's identity using the physical exit and the
exchanged sums on the same coupled kept trajectory. -/
theorem shortLagCompactF54At_of_keptGluePosSeed
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (r d κ κ' ρ B : ℝ) (hr : r ≤ 1) (hd : 0 < d)
    (Z : (P.weights.weights × DressedSourceParameter P.hRun.selection.s.val
      P.hRun.selection.b) → ℝ → ℕ → ℝ → ℂ)
    (hPeriod : P267RatioPeriodPassage P.hRun.selection.P d Z)
    (hGlue : RouteBKeptPhysicalGlueWithGuardsOnPosSeed P.hRun.selection.P d Z κ κ' ρ B)
    (hH3 : RouteBTransportedLeafH3AtForWordsCert P.hRun.selection.P 1 r) :
    ShortLagCompactF54At P r := by
  obtain ⟨dH3, hdH3, hAt⟩ := hH3
  refine ⟨min d dH3, lt_min hd hdH3, ?_⟩
  intro i Ac D g hg cL V hfin hPinned
  have hgGlue : |g| < d := by
    simpa [Real.norm_eq_abs] using (lt_min_iff.mp hg).1
  obtain ⟨Tk, hSeed, hWitness, hBudget, hWord, hSmall, hCut, hWindow, hColour⟩ :=
    hGlue i g hgGlue 2 le_rfl
  obtain ⟨T, Uord, k, w, C, hT, hLoc, hFinish⟩ :=
    hAt i g (lt_min_iff.mp hg).2 cL V hfin hPinned
  let Y j := routeBScalarCoupledWords (Tk.plane j) (packet9ChiralityTransport D cL)
  have hExit : RouteBSelectedPhysicalScalarExitAtWordsCert D g r cL Y :=
    (routeB_keptCoupledScalarExit_of_windowGuards_posSeed P.hRun.selection.P).choose_spec.2
      i g κ κ' ρ B r 2 le_rfl cL (Z i g) hBudget hWord
      (fun j => ⟨hSmall j, hPeriod i g hgGlue j⟩) hCut hWindow Tk
      (fun j => (hWitness j 2 (by decide) le_rfl).2.2)
  refine hFinish r le_rfl hr Y hExit ?_
  exact routeB_coupledKeptWords_exchangedSum_eq D g κ κ' ρ B 2 le_rfl cL V hfin
    Tk hSeed hColour hPinned T Uord k w C hT hLoc
    (fun j s col => routeB_scalarHistoryIntegrable_of_finiteVariation P.hRun.selection.P
      i g j (hLoc j).1 (Y j) s col)
    (fun j s col => (hLoc j).2.2.2.1 Fin.elim0 col s (by omega) ⟨.inr 1⟩) r

private theorem shortLagCompactF54At_on_of_approvedInputs
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (r : ℝ) (hr : r ≤ 1) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected := packet8_shortLagSelected_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall
    let P := hSelected.choose
    ShortLagCompactF54At P r := by
  classical
  intro hBulk hL ε hε hsmall hSelected P
  let S := P.hRun.selection
  let Index := P.weights.weights × DressedSourceParameter S.s.val S.b
  by_cases hIndex : Nonempty Index
  · let D₀ := packet7C3SelectedChart S.P (Classical.choice hIndex)
    obtain ⟨d, hd, Z, hPeriod, κ, κ', ρ, B, hGlue⟩ :=
      routeB_keptGlueWithGuards_onShortLag_of_approvedInputsPosSeed
        hBulk hL hksw hPrinted F hF D₀
    have hIncoming := packet9RouteB_selectedLocalizedIncoming_of_approvedInputs
      P.hRun.support.val P.hRun.support.property hPrinted
    obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hConstants⟩ := hSelected.choose_spec
    obtain ⟨_, _, _, _, _, _, _, _, hCaps⟩ := hConstants
    have hH3 := routeB_shortLagLeafH3_of_incoming_and_physicalExitForWordsCert_at_retainedCap
      hBulk hL hksw hPrinted F hF hIncoming (hCaps hIncoming).1
    exact shortLagCompactF54At_of_keptGluePosSeed P r d κ κ' ρ B hr hd Z hPeriod hGlue
      (hH3 1 r zero_lt_one (by linarith only [Real.pi_gt_three]))
  · refine ⟨1, zero_lt_one, fun i => ?_⟩
    exact (hIndex ⟨i⟩).elim

/-- The coefficient RG theorem from the two remaining inputs. -/
theorem coefficientRgTheorem_of_approvedInputs
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    CoefficientRgTheorem := by
  refine coefficientRgTheorem_of_shortLag_endToEnd_of_approvedInputs hksw hPrinted ?_
  intro F hF
  apply shortLagCompactF54At_on_of_approvedInputs hksw hPrinted F hF
  exact (min_le_right ..).trans (min_le_left ..)

end TiltedIsing.Impl.RG.Weak51
