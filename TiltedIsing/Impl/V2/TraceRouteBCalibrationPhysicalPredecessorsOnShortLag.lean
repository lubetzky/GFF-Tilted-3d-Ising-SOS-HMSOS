-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalPredecessorsOnShortLag
import all TiltedIsing.Impl.RG.RouteBCalibrationPhysicalPredecessorsOnShortLag
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap
public import TiltedIsing.Impl.V2.TraceFiniteWindowSignedShellRatioTransportedFromPassages

public import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalPredecessors

import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersOnShortLag

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages

import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits

import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected

import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected

import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights

import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity

public section

open Filter MeasureTheory TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters

/-- Trace selection variant of the declaration at `RouteBCalibrationPhysicalPredecessorsOnShortLag.lean`. -/
theorem routeB_physicalLogOrdersWithPredecessors_on_shortLag_forTrace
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
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧ RouteBPhysicalLogOrdersWithPredecessorsOn sel.P d Z := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  let P := sel.P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨σ,hσ,hPhysical⟩ := packet9UVPhysicalBall_on_vacuumPacket P
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hBallUV⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  obtain ⟨dReg,hdReg,hReg⟩ := selectedFiniteWindow_scalarHistoryRegularity_of_flatBeta_and_physicalBall
    P D₀ ε C r hε hsmall hC hr hFlat hσ
    (fun i {L} hPos hSide => hPhysical i (L := L) hPos hSide Fin.elim0 Fin.elim0)
  obtain ⟨dVac,hdVac,hVac⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_flatBeta_and_ratioPassages
    P D₀ C r dZ hC hr hdZ hFlat Z hCut hPeriod hNative
  obtain ⟨A,hA,hOrders⟩ := routeB_selectedFixedPeriodLogOrdersWithPredecessors_of_markedRowsUpTo P
  obtain ⟨B,ρmin,_,hAB,_,hRows⟩ :=
    selectedP267MarkedRowsUpTo_allDepths_of_flatBeta_and_uvGuards P D₀ 1 A C r dZ
      one_pos hC hr hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρmin (32 * Real.sqrt (384 / Real.pi^2))
  obtain ⟨κ,κ',dA,hκ,hκ',_,hdA,hRows⟩ := hRows ρ (le_max_left ..)
  obtain ⟨dG,hdG,hGuard⟩ := selectedP267MarkedUVGuards_of_physicalBall_and_regularity P ε
    hε hsmall hσ (fun i L hPos hSide => hPhysical i hPos hSide Fin.elim0 Fin.elim0)
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let d := min (min dA dG) (min (min dZ σ.val) (min dReg dVac))
  have hd : 0 < d := lt_min (lt_min hdA hdG) (lt_min (lt_min hdZ hσ') (lt_min hdReg hdVac))
  have hdZ' : d ≤ dZ :=
    (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine ⟨d,hd,Z,(fun i g hg => hPeriod i g (hg.trans_le hdZ')),?_⟩
  intro i g hg D j m hm
  have hgA := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgG := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgZ := hg.trans_le hdZ'
  have hgσ : ‖(g : ℂ)‖₊ < σ := by
    have h := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
    exact_mod_cast (show ‖(g : ℂ)‖ < (σ : ℝ) by simpa [Complex.norm_real, Real.norm_eq_abs] using h)
  have hRegular := hReg i g (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hVacuum := hVac i g (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  let a (col : Fin 3) (χ : Bool) : ℂ := if col = packet9MarkedChiralityColour χ then 1 else 0
  have hG := hGuard i g hgG a
    (hRegular.mono fun L hL hPos => (hL hPos).mono fun N hN B col => hN _)
  have hAll := hRows i g hgA a ((hG.and hRegular).mono fun L hL hPos =>
    ((hL.1 hPos).and (hL.2 hPos)).mono fun _ hN =>
      ⟨hN.1.1,hN.1.2.1,fun {_} F => hN.2 (packet9BareProfileFourier F (packet9InitialDensity D g)),hN.1.2.2.2⟩)
  have hReady : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
      RouteBMarkedScalarWindowRegularity ⟨D,L,hL,N⟩ g j m := by
    filter_upwards [hG,hRegular,hVacuum j,packet8_fixedShell_eventually_lt_jointStop D j] with
      L hG hReg hVac hStop hPos
    filter_upwards [hG hPos,hReg hPos,hVac hPos] with N hG hReg hVac
    have hIR : irModes (packet7InitialRadius D) L ⊆ irModes (gmt20NativeUVRadius N) L := by
      intro q hq
      by_contra hn
      exact (not_lt_of_ge (hG.1.trans
        (le_planeNorm_of_not_mem_irModes ((packet7InitialRadius_pos D).trans_le hG.1) hPos hn)))
        (Finset.mem_filter.mp hq).2
    exact ⟨hStop hPos N,hIR,fun J => hReg (packet9BareProfileFourier J (packet9InitialDensity D g)),hVac⟩
  have hMarks := (hAll (max 2 m) (le_max_left ..) j).mono_sourceCap (le_max_right ..)
  obtain ⟨V,Y,hPlaneMass,_,hPredecessors,hRead⟩ := hOrders i g j m hm κ κ' ρ B (Z i g j) hAB (le_max_right ..)
    ((hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ j) (hCut i g hgZ j) hReady hMarks
  refine ⟨V,Y,hPlaneMass,⟨κ,hκ,hPredecessors⟩,?_⟩
  intro J band hJ
  obtain ⟨δ,B',hBall⟩ := (hBallUV i g hgZ hm J band hJ).1 j
  obtain ⟨bound,hBound,hFixed,hOuter⟩ := hRead J band hJ
  have hMoving := packet9MarkedCutoffFree_read_tendsto_of_ratioBall D g J j (Z i g) hJ hgσ
    (hPhysical i) hBall (fun k _ => hPeriod i g hgZ k) (fun k _ => hCut i g hgZ k)
  refine ⟨δ,B',hBall,bound,hBound,?_,hOuter⟩
  filter_upwards [hMoving,hFixed] with L hMoving hFixed hPos
  exact ⟨(hFixed hPos).1,(hFixed hPos).2.1,(hMoving hPos).2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
