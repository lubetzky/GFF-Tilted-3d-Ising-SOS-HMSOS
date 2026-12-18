-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.AtomicDensityDefectFromShortLag

public import TiltedIsing.Impl.RG.DensitySelectedCountedPhysicalFlow


public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform

public import TiltedIsing.Impl.Reference.SelectedAllDepthComparison

public import TiltedIsing.Impl.RG.DensityShortLagPreselectionUnitDegree

public import TiltedIsing.Impl.RG.DensityShortLagOrdinaryUVScaleCap

public import TiltedIsing.Impl.RG.RouteBReferenceIncomingH3ScaleCap

public import TiltedIsing.Impl.RG.RouteBCalibrationSelectedSignedRead

import Mathlib.Topology.MetricSpace.Basic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Metric Packet3 Set Transfer Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Reference.GMT17Printed

local notation "X" => SourceRGRawSourceSpace

/-- Trace selection variant of the declaration at `AtomicDensityShortLagSupply.lean`. -/
theorem packet8_atomicDensitySupply_on_shortLagCappedSelection_forTrace
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let selected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (selected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (selected F hF).choose_spec.2.2.1
    (∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) →
    (∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E) →
    Packet8AtomicSupplyOn I hCaps (fun P => ∃ C > (0 : ℝ), Packet8AtomicDensityOn P C) := by
  intro selected I hCaps hClosed hRows F hF
  dsimp only
  intro _ _
  obtain ⟨_, _, _, _, hQuartic, _, _, _, _, _, hHistoryMark, _, hCal, _, _, hCausalCaps, hScale, _⟩ :=
    (selected F hF).choose_spec
  let P := I F hF
  have hSampled : P.hRun.selection.s.val ≤
      (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val :=
    hScale.trans (min_le_left ..)
  have hShort : P.hRun.selection.s.val ≤
      (packet8_markedContraction_le_of_shortLagComparison.{0} P.hRun.support.val
        P.hRun.support.property hPrinted).choose :=
    hScale.trans (min_le_right ..)
  obtain ⟨K, C, θ, E, hC, hθ, hRate, hFlow⟩ := hRows F hF
  obtain ⟨B, hDefect⟩ := packet8_atomicDensityDefect_of_flowInputs_and_shortLag
    (I F hF) hPrinted hQuartic hSampled hCausalCaps.toCausalFlowCaps hHistoryMark hShort hC hθ hRate hFlow
  obtain ⟨r, rho, hR1, hClosed⟩ := hClosed F hF
  exact packet8_atomicDensityOn_of_stoppedDensityScaleCap_and_signedDefect
    (I F hF) hPrinted hQuartic hCal hSampled hR1 hClosed hDefect

end TiltedIsing.Impl.RG.Weak51
