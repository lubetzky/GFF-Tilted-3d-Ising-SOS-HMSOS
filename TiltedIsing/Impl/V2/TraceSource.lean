-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.TraceCanonical
public import TiltedIsing.Impl.V2.TraceDressing
public import TiltedIsing.Impl.V2.TraceFirstStep
public import TiltedIsing.Impl.RG.NativeLatticeTelescope
public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.BulkFirstStepRates

public section

namespace TiltedIsing.V2

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Transfer

/-- Above a common cutoff, the selected trace carries the canonical limit and
bulk-source estimates at the scale of its aligned pick. -/
theorem traceColdSourceV2_1 {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hDressing : TraceDressingBoundV2_1 P.hRun.selection)
    (hFirst : P188.Along P.hRun.selection fun _ T => TraceFirstStepV2_1 T)
    (hCorrected : Packet8AtomicCorrectedOn P)
    (hShell : Packet9SelectedNativeSourceShellByEdgeSetOn P)
    (hCausal : Packet8SelectedCausalFlowCapsAlongWithRunningDisc P.hRun.selection) :
    let Q := P.toPacket10SectorLawStoppedProducerInputsOn
    let S := P.hRun.selection
    ∃ C s₀ M base : ℝ, 0 < C ∧ 0 < s₀ ∧ 0 < M ∧
      ∀ β₀ : ℝ, base ≤ β₀ →
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q β₀).threshold ≤ β)
          (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
          let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
          let U := Q.pressureChart β A.stopped hb x y hx
          let ν := U.data.law A.point.val A.point.property
          let T := A.trajectory
          let z := coefficientRgMovingScale S.B.val S.q.val β
          z = Q.nativeScale β ⟨(x, y), hx⟩ ∧
          CanonicalLimitV2_1 (F.D.slice β) hb (coefficientRgSlopeMemSlice F.range hx β)
            (U.data.weights A.point.val A.point.property) ν ∧
          T.IsMatched ∧ T.SourceShellSummabilityByEdgeSet ∧ TraceFirstStepV2_1 T ∧
          (∃ (a c K : P188.Pos) (r : NNReal), 0 < r ∧ P188.Corrected T a c K r) ∧
          (∃ (J : JetFlowConstants) (b m k p l : ℝ), 0 < l ∧ 0 < m ∧
            J.c₁ / J.cΓ * (m * z) ≤ 1 / 4 ∧
            Packet8SelectedCausalFlowCaps T J b m k p l ∧ Packet8SelectedRunningDisc T J) ∧
          physicalChartParameterNorm T.parameter.val ≤ M * z ∧
          (∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.sourceLimit (E := E)) ∧
          (∀ E : Finset CoefficientRgEdge, ∃ r : ℝ, 0 < r ∧
            ∀ u : CoefficientRgFiniteSource E, ‖u‖ < r → Summable (fun j => T.shellSource j u)) ∧
          ∃ R : CoefficientRgBulkSourceResponseData ν, R.C ≤ C ∧ s₀ ≤ R.s₀ := by
  intro Q S
  obtain ⟨M, hDress⟩ := hDressing
  obtain ⟨a, c, K, r, hr, hCorrected⟩ := hCorrected
  obtain ⟨J, b, m, k, p, l, _, hm, _, _, hl, _, hCaps, hDisc⟩ := hCausal
  have hAlong : P188.Along S (fun d T =>
      physicalChartParameterNorm T.parameter.val ≤ M.val * d ∧
      TraceFirstStepV2_1 T ∧ P188.Corrected T a c K r ∧
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T J b m k p l ∧
      Packet8SelectedRunningDisc T J) := by
    filter_upwards [hDress, hFirst, hCorrected, hCaps, hDisc] with β hD hF hC hP hR
    intro h ξ i sites
    exact ⟨hD h ξ i sites, hF h ξ i sites, hC h ξ i sites, (hP h ξ i sites).1,
      (hP h ξ i sites).2, hR h ξ i sites⟩
  obtain ⟨alongBase, hAlongAt⟩ := along_stopped P.hRun hAlong
  obtain ⟨shellBase, hShellAt⟩ := eventually_atTop.mp hShell
  obtain ⟨C, s₀, hC, hs₀, hCanonical⟩ := traceCanonicalResponseV2_1 Q
  have hDecay := firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property
  have hQuarter : ∀ᶠ β : ℝ in atTop,
      J.c₁ / J.cΓ * (m * coefficientRgMovingScale S.B.val S.q.val β) ≤ 1 / 4 := by
    have hLimit := (hDecay.const_mul m).const_mul (J.c₁ / J.cΓ)
    rw [mul_zero, mul_zero] at hLimit
    exact hLimit.eventually_le_const (by norm_num)
  refine ⟨C, s₀, M.val, max (max alongBase P.hRun.cutoff)
    (max shellBase (packet8_stoppedReference_of_packet5On P).base), hC, hs₀, M.property, ?_⟩
  intro β₀ hbase
  have hAlongBase : alongBase ≤ β₀ := (le_max_left ..).trans ((le_max_left ..).trans hbase)
  have hCut : P.hRun.cutoff ≤ β₀ := (le_max_right ..).trans ((le_max_left ..).trans hbase)
  have hShellBase : shellBase ≤ β₀ := (le_max_left ..).trans ((le_max_right ..).trans hbase)
  have hReference : (packet8_stoppedReference_of_packet5On P).base ≤ β₀ :=
    (le_max_right ..).trans ((le_max_right ..).trans hbase)
  filter_upwards [hCanonical, hQuarter] with β hCanonical hQuarter
  intro hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q
        P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCut).trans hβ
  obtain ⟨_, _, hd, _⟩ := P.hRun.run_eq β hβG hb x y hx
  obtain ⟨hDress, hFirst, hCorrected, hMatched, hCaps, hDisc⟩ :=
    hAlongAt β₀ hAlongBase β hβ hb x y hx
  obtain ⟨hCan, hResponse⟩ := hCanonical A
  have hDressingAt : physicalChartParameterNorm A.trajectory.parameter.val ≤
      M.val * coefficientRgMovingScale S.B.val S.q.val β := by
    rw [hd]
    exact hDress
  exact ⟨hd, hCan, hMatched, hShellAt β₀ hShellBase hReference β hβ hb x y hx,
    hFirst, ⟨a, c, K, r, hr, hCorrected⟩, ⟨J, b, m, k, p, l, hl, hm, hQuarter, hCaps, hDisc⟩,
    hDressingAt, A.logMgf, traceShellSummableV2_1 hF Q β₀ hβ hb hx, hResponse⟩

end TiltedIsing.V2
