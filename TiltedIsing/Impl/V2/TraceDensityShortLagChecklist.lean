-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagChecklist
import all TiltedIsing.Impl.RG.DensityShortLagChecklist
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceDensityShortLagClosedProbe
public import TiltedIsing.Impl.V2.TraceDensityShortLagRowsProbe

public import TiltedIsing.Impl.RG.DensityShortLagRowsProbe

public import TiltedIsing.Impl.RG.DensityShortLagWardVolume

public import TiltedIsing.Impl.RG.DensityShortLagWardEndpoints

import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

import all TiltedIsing.Impl.RG.AtomicDensityStoppedScaleCap

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge MeasureTheory Metric Packet3 Set

open Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Brouwer

open scoped ContDiff Topology

/-- Trace selection variant of the declaration at `DensityShortLagChecklist.lean`. -/
theorem packet8_shortLagLeaf_rows_and_closed_of_checklist_forTrace
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let volume (F : Family) (hF : Admissible F) :=
      let support := (I F hF).hRun.support
      selectedNativeOneSourceComplexDisc_with_finiteDensityLimits_of_proposition10
        support.val support.property hPrinted
    let disc (F : Family) (hF : Admissible F) :=
      let P := I F hF
      let hs : P.hRun.selection.s.val ≤ (volume F hF).choose := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hScale, _⟩ :=
          (hSelected F hF).choose_spec
        have hSampled : P.hRun.selection.s.val ≤
            (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val :=
          hScale.trans (min_le_left ..)
        exact (packet8AtomicDensityStoppedScaleCap_spec hSampled).2.2.2.1
      (volume F hF).choose_spec.2 P.hRun.selection.P hs
    let endpoints (F : Family) (hF : Admissible F) (R : ℝ) :=
      let member := (I F hF).hRun.selection.P
      packet8_shortLagWardEndpointTests_of_selectedMember member
        (fun i => (packet7C3Parameters (packet7C3SelectedChart member i)).toWard 0)
        (disc F hF).choose_spec.choose_spec.1.1 R
    (hComparison : ∀ F hF, Packet8ShortLagPrimitiveComparisonOn (I F hF)) →
    (hWard : ∀ F hF, let hDisc := disc F hF
      let D := packet7C3SelectedChart (I F hF).hRun.selection.P
      ∃ R > 0, let hEndpoints := endpoints F hF R
        let uv := hEndpoints.choose_spec.2.2.choose
        let A := hEndpoints.choose_spec.2.2.choose_spec.choose
        ∃ r s : ℝ, 0 < r ∧ r ≤ hEndpoints.choose ∧ 0 < s ∧ s ≤ r ∧ ∃ S,
          (∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R)) ∧
          Packet8ShortLagMovingColumns D hDisc.choose_spec.choose r R S ∧
          Packet8ShortLagTerminalTests r R S ∧
          Packet8ShortLagRealWard R s uv A S) →
    (∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E) ∧
    (∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) := by
  intro hBulk hL ε hε hsmall hSelected I volume disc endpoints hComparison hWard
  constructor
  · apply packet8_shortLagLeaf_rows_of_countedRows_forTrace hksw hPrinted
    intro F hF
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFlow, _⟩ :=
      (hSelected F hF).choose_spec
    obtain ⟨κ, ρ, B, Q, hQ, hAlong⟩ := hFlow
    obtain ⟨E, hSigned⟩ := hComparison F hF
    exact ⟨κ, ρ, B, Q, E, hQ, hAlong, hSigned⟩
  · apply packet8_shortLagLeaf_closed_of_wardData_forTrace hksw hPrinted
    intro F hF
    obtain ⟨R, hR, r, s, hr, hSub, hs, _, S, hShell, hMoving, hTerminal, hReal⟩ :=
      hWard F hF
    let hEndpoints := endpoints F hF R
    let uv := hEndpoints.choose_spec.2.2.choose
    let A := hEndpoints.choose_spec.2.2.choose_spec.choose
    obtain ⟨hUV, hAmplitude, _, hTests, _⟩ := hEndpoints.choose_spec.2.2.choose_spec.choose_spec
    have hBall : ball (0 : ℂ) r ⊆ ball 0 hEndpoints.choose := ball_subset_ball hSub
    refine Packet8ShortLagWardDataOn.of_movingColumns_and_realOverlap
      hr (hSub.trans hEndpoints.choose_spec.2.1) hR hs uv A S
      (disc F hF).choose_spec.choose_spec.2 (fun i w g hg => hUV i w g (hBall hg)) hShell
      (fun i w g hg => hAmplitude i w g (hBall hg)) hMoving ?_ hReal
    intro i w φ hφ hCompact hSupport
    obtain ⟨terminal, hHolomorphic, hSum⟩ := hTerminal i w φ hφ hCompact hSupport
    obtain ⟨hUVTest, hAmplitudeTest⟩ := hTests i w φ hφ hCompact hSupport
    exact ⟨terminal, hHolomorphic, hSum, hUVTest.mono hBall, hAmplitudeTest.mono hBall⟩

end TiltedIsing.Impl.RG.Weak51
