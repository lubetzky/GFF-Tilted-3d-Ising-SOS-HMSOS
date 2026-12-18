-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.S8SelectedCausalMatchExactScale

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8SelectedMatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiver
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8InitialBounds
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ColdSeed
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped Classical ENNReal

local instance stoppedP188OccurrenceOrderExactScale : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Package the member used for the stopped comparison as one selection.
The comparison and the stored run can use the same matched flow and the same
source coordinates at every receiving frame. -/
theorem s8Stopped_exists_p188Selection_of_selectedCausalMatchExactScale
    {F : Family} (hF : Admissible F) {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {p : P188.Pos} (hG : S8SelectedReceiverGuards S p)
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    {lo : ℝ} {hlo : 0 < lo}
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    {I B : ℝ} (C : JetFlowConstants) (hSampled : S8SelectedStoppedSampledReserveAt S lo I C)
    (hB : 0 ≤ B) (hMatch : S8SelectedCausalMatchExactScale S B) :
    ∃ (P : P188.Selection F W S.support) (K cPlanar Eseed Etrim : ℝ),
      P.B = S.Cd ∧ P.q = S.cd ∧ P.s = S.s ∧ P.b = S.b ∧
      HEq P.P S.P ∧ P.ε = S.ε ∧ P.a = S.A ∧
      0 < K ∧ 0 < cPlanar ∧ 0 < Eseed ∧ 0 < Etrim ∧ C.κ ≤ K ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ ∧
      50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar) ≤ C.ρ ∧
      ∀ β (h : P.start ≤ β) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
        let T := P188.run P β h ξ i sites
        let d := coefficientRgMovingScale S.Cd S.cd β
        let s := infraredScale T.native.shell 0
        ‖T.parameter.val‖ ≤ S.Y * d ∧ T.IsMatched ∧ T.scale = S.s ∧
        (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated 0).FiniteAt
          S.κ S.ρ s ∧
        T.compensated.normAt (2 * C.κ) (2 * C.ρ) s ≤ ENNReal.ofReal (Eseed * d) ∧
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta = d ∧
          T.history = flow.flow.history ∧ T.normalization.Z = flow.referenceNormalization ∧
          (@JetKernel.trim (jetF54SamplingKernel T.native) _ T.compensated T.native.shell 0).normAt
            C.κ C.ρ (infraredScale T.native.shell 0) ≤ ENNReal.ofReal (Etrim * d) ∧
          (∀ j, |T.normalization.z j| ≤ 1 / 192) ∧
          ∀ j, SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j) ∧
            SourceRGShellBounds T.native j (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells j) ∧
            SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j) := by
  obtain ⟨K, cPlanar, Etrim, hK, hcPlanar, hEtrim, hκS, hCalcRate, hρS, hCalc, hCost,
    hDegree, hRun⟩ :=
    s8Stopped_matchedTrajectory_of_selectedSampledReserve hG hCap C hSampled B hB
  obtain ⟨Eseed, hEseed, hSeed⟩ :=
    s8Stopped_compensatedSeed_of_stoppedPreflight hCap C hκS hρS hG.scale_le_one
  obtain ⟨N, _, hReceiver⟩ := s8NativeSectionReceiver_afterFloor_of_selectedGuards S p 0 hG
  have hTori : ∀ᶠ β : ℝ in atTop,
      ∀ ξ : F.K, ∃ T : RGTorusShape, T ∈ (F.D.slice β).tori ∧ N ≤ T.scale := by
    by_cases hKnonempty : F.K.Nonempty
    · filter_upwards [eventually_exists_torus_ge_scale hF.1 hKnonempty hF.2.2.2] with β hβ
      exact fun _ => hβ N
    · exact Eventually.of_forall fun _ ξ => (hKnonempty ⟨ξ.val, ξ.property⟩).elim
  obtain ⟨start, hStart⟩ := eventually_atTop.mp
    (hF.2.2.1.and (hTori.and (hMatch.and ((hReceiver N le_rfl).and (hRun.and hSeed)))))
  let cold β h := (hStart β h).1
  have hPick (β : ℝ) (h : start ≤ β) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord) :
      let d := coefficientRgMovingScale S.Cd S.cd β
      let cert := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β (cold β h)
        ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
      ∃ (y : DressedSourceParameter S.s.val S.b)
        (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel cert (S.P.K i)
          S.P.packingSize (S.P.packing i) sites y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
        (c : SourceCriticalCoordinates),
        let T : Packet8NativeTrajectoryAt (cold β h) ξ.property i.val d :=
          ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, c⟩
        let s := infraredScale T.native.shell 0
        ‖y.val‖ ≤ S.Y * d ∧ T.IsMatched ∧
        (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated 0).FiniteAt
          S.κ S.ρ s ∧
        T.compensated.normAt (2 * C.κ) (2 * C.ρ) s ≤ ENNReal.ofReal (Eseed * d) ∧
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta = d ∧
          T.history = flow.flow.history ∧ T.normalization.Z = flow.referenceNormalization ∧
          (@JetKernel.trim (jetF54SamplingKernel T.native) _ T.compensated T.native.shell 0).normAt
            C.κ C.ρ (infraredScale T.native.shell 0) ≤ ENNReal.ofReal (Etrim * d) ∧
          (∀ j, |T.normalization.z j| ≤ 1 / 192) ∧
          ∀ j, SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j) ∧
            SourceRGShellBounds T.native j (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells j) ∧
            SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j) := by
    intro d cert
    obtain ⟨L, hL, hSize⟩ := (hStart β h).2.1 ξ
    obtain ⟨y, hw, hy, hFlow⟩ := (hStart β h).2.2.1 (cold β h) ξ i sites
    have hShape : rgTorusShapeNorm L ≤ S.H.val :=
      ((F.D.slice β).bounded_shape L hL).trans ((F.D.shapeConstant_bound β (cold β h)).trans S.shape)
    obtain ⟨G, hTwist⟩ := physicalT3_exists_grid_of_twist L (fun _ => 1)
    have hUnit : IsUnitTwist G.twist :=
      hTwist.symm ▸ (show IsUnitTwist (fun _ => 1) from ⟨rfl, norm_one, norm_one⟩)
    obtain ⟨frame, hf, hyf, m, ix, _⟩ :=
      (hStart β h).2.2.2.1 (cold β h) ξ i y sites hy hw hL hSize hShape G hUnit
    let q : S8SelectorPoint S N β :=
      ⟨cold β h, ξ, i, y, hy, sites, L, hL, hSize, hShape, G, hUnit, frame, hf, hyf, m, ix⟩
    obtain ⟨κ, ρ, flow, hCausal, hReal, hV, hUniform, hDecay⟩ := hFlow
    obtain ⟨hm, hAt⟩ := (hStart β h).2.2.2.2.1 q hw
    obtain ⟨c, hMatched, hEndpoint, hHist, hZ, _, _, hTrim, hRatio, hShell⟩ :=
      hAt flow hV hReal hCausal hUniform hDecay.le hy
    obtain ⟨hWide, hSeed⟩ := (hStart β h).2.2.2.2.2 q hm c hy
    have hFinite := q.finite_of_compensatedBudget hw
      (le_mul_of_one_le_left S.κ.property.le (by norm_num : (1 : ℝ) ≤ 2)) le_rfl
      (hEndpoint ▸ hWide)
    refine ⟨y, hm, c, hy, hMatched, ?_, hSeed, κ, ρ, flow, hV.trans hEndpoint.symm, hCausal,
      hUniform, hDecay, hHist, hZ, hTrim, hRatio, hShell⟩
    change (PhysicalT2BulkHistory.input (movingNativeChart (S.P.O q.i q.y))
      (q.toNativeTrajectory hm c).compensated 0).FiniteAt S.κ S.ρ _
    rw [hEndpoint]
    exact hFinite
  let P : P188.Selection F W S.support := {
    ε := S.ε
    s := S.s
    b := S.b
    P := S.P
    a := S.A
    B := S.Cd
    q := S.cd
    start := start
    cold := cold
    pick := fun β h ξ i sites =>
      let H := hPick β h ξ i sites
      ⟨⟨H.choose, H.choose_spec.choose⟩, H.choose_spec.choose_spec.choose⟩ }
  refine ⟨P, K, cPlanar, Eseed, Etrim, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl,
    hK, hcPlanar, hEseed, hEtrim, hCalcRate, hCalc,
    hCost, hDegree, ?_⟩
  intro β h ξ i sites T d s
  obtain ⟨hy, hMatched, hFinite, hSeed, hFlow⟩ :=
    (hPick β h ξ i sites).choose_spec.choose_spec.choose_spec
  exact ⟨hy, hMatched, rfl, hFinite, hSeed, hFlow⟩

end TiltedIsing.Impl.RG.Packet3
