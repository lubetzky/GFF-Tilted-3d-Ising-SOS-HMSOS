-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedCompactCertified
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedS8Alignment
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedMemberAlignment
import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelectedMember

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal

local instance compactPreparationOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- The matched native trajectory and finite-source readout retained by a
prepared point. The pressure vacuum and the empty-support floor agree. -/
@[expose] def PacketFiveCanonicalPreparedAt.HasStoppedReadout
    {F : Family} {β : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {ξ : F.K} {w : LiquidHoneycombWeights} {H εP Buv rate : ℝ}
    {Nseed NP : ℕ} {c C₀ Cr s₀ : ℝ} {radius : Finset CoefficientRgEdge → ℝ}
    (A : PacketFiveCanonicalPreparedAt windowsFilter hb ⟨ξ.val, F.range ξ.property⟩ w
      H εP Buv rate Nseed NP c C₀ Cr s₀ radius) (d : ℝ) : Prop :=
  ∃ (hd : A.d = d) (T : Packet8NativeTrajectoryAt hb ξ.property w d),
    (hd ▸ A.member) = T.toActiveCarrier ∧ T.IsMatched ∧
    ∃ R : Packet10SectorStoppedNativeReadout T,
      A.vacuum = R.vacuum ∧ R.size ∅ = NP ∧
      PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) w
        (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
        R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size H

/-- A joint readout on the bounded, matched S-8 endpoint, with radii and
normalization constants fixed before temperature. -/
@[expose] def PacketFiveAlignedS8MemberReadouts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (εP Buv rate : ℝ) (Nseed : ℝ → ℕ) (lower upper Cr : {v : ℝ // 0 < v})
    (r stopRadius error : Finset CoefficientRgEdge → ℝ) (sites : ℕ ≃ HexCoord) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∃ floor : Finset CoefficientRgEdge → ℕ,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights),
      ∃ (y : DressedSourceParameter S.s.val S.b) (critical : SourceCriticalCoordinates),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      let cert := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb
        ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
      let d := coefficientRgMovingScale S.Cd S.cd β
      ∃ hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel cert (S.P.K i)
        S.P.packingSize (S.P.packing i) sites y) S.A S.markDegree 0 ≤ ENNReal.ofReal d,
      let T : Packet8NativeTrajectoryAt hb ξ.property i.val d :=
        ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, critical⟩
      let D := rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
      T.IsMatched ∧
      S8NativeWindowsAt hb ξ i y sites (hm.trans_lt ENNReal.ofReal_lt_top) (Nseed β) Buv rate ∧
      ∃ (R : Packet10SectorStoppedNativeReadout T) (B : HmsosCanonicalAnalyticBulkResponse),
        R.error = error ∧ R.size = floor ∧ B.C = Cr.val ∧ B.s₀ = S.s.val / 2 ∧
        (∀ E, (B.sourceFunctional E).radius = r E) ∧
        (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
        (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) ∧
        (∀ E, stopRadius E ≤ R.radius E ∧ stopRadius E < (R.response E).radius) ∧
        HmsosTunedBulkNormalizationAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
          i.val (R.size ∅) lower.val upper.val (hmsosCanonicalBulkExponent D R.vacuum) ∧
        |hmsosCanonicalBulkExponent D R.vacuum - Real.log i.val.a -
          freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ εP ∧
        PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
          D R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size S.H.val

/-- Package canonical preparation on the chosen S-8 endpoints, with one
analytic radius and comparison radius per support before temperature.
Retain the marked S-8 endpoint and matched stopped readout at each
selected prepared point. -/
theorem physicalPacketFive_compactPreparation_of_alignedS8Readouts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {H εP Buv rate : ℝ} (hShape : H ≤ S.H.val) (Nseed : ℝ → ℕ)
    (lower upper Cr : {v : ℝ // 0 < v})
    (r stopRadius error : Finset CoefficientRgEdge → ℝ)
    (hr : ∀ E, 0 < r E) (hStopRadius : ∀ E, 0 < stopRadius E)
    (sites : ℕ ≃ HexCoord)
    (hReadouts : PacketFiveAlignedS8MemberReadouts S εP Buv rate Nseed lower upper Cr
      r stopRadius error sites) :
    ∃ P : PacketFiveCanonicalPreparedCompactSelection windowsFilter F W H εP Buv rate Nseed,
      ∀ β hβ hb, ∃ floor : Finset CoefficientRgEdge → ℕ, P.size β hβ hb = floor ∅ ∧
        ∀ ξ w, (P.selected β hβ hb ξ w).HasWindows ∧
          (P.selected β hβ hb ξ w).HasSourceEstimate error floor ∧
          (P.selected β hβ hb ξ w).S8Aligned S hb ξ w sites ∧
          (P.selected β hβ hb ξ w).HasStoppedReadout (ξ := ξ)
            (coefficientRgMovingScale S.Cd S.cd β) := by
  let radius E := min (r E) (2 * stopRadius E)
  let s₀ : {v : ℝ // 0 < v} := ⟨S.s.val / 2, half_pos S.s.property⟩
  apply physicalPacketFive_compactPreparation_of_certifiedReadouts lower upper Cr s₀ radius error
    (fun E => lt_min (hr E) (mul_pos two_pos (hStopRadius E)))
    (fun {β hb ξ w _ _ _ _ _ _} A =>
      A.S8Aligned S hb ξ w sites ∧
        A.HasStoppedReadout (ξ := ξ) (coefficientRgMovingScale S.Cd S.cd β))
  filter_upwards [hReadouts] with β hAt
  obtain ⟨floor, hAt⟩ := hAt
  refine fun hb => ⟨floor, fun ξ i => ?_⟩
  obtain ⟨y, critical, hy, hm, hMatch, hWindows, R, B, hError, hSize, hC, hs, hR, hUV, hShell,
    hDisc, hNorm, hPressure, hSource⟩ := hAt hb ξ i
  obtain ⟨A, hd, hMember, hκ, hρ, hVac, hWindowsA, hSourceA⟩ :=
    physicalPacketFive_preparedCanonicalAt_of_s8MemberReadout
      S hb ξ i y sites critical hm stopRadius hStopRadius hShape hWindows R B
      hC hs hR hUV hShell hDisc hNorm hPressure hSource
  have hAligned := A.s8Aligned_of_selectedMember S hb ξ i y sites hy critical hm hκ hρ hd hMember
  let T : Packet8NativeTrajectoryAt hb ξ.property i.val (coefficientRgMovingScale S.Cd S.cd β) :=
    ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, critical⟩
  have hSourceH : PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
      (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
      R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size H := by
    intro E U hU hUShape hUSize X hX twist hTwist hUnit
    exact hSource E U hU (hUShape.trans hShape) hUSize X hX twist hTwist hUnit
  refine ⟨hSize ▸ A, ?_⟩
  cases hSize
  exact ⟨hWindowsA, hError ▸ hSourceA, hAligned,
    hd, T, hMember, hMatch, R, hVac, rfl, hSourceH⟩

end TiltedIsing.Impl.RG.Packet3
