-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedS8Windows
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedMemberAlignment

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal

local instance preparedS8MemberOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ (ℤ))))

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- Prepare the supplied S-8 endpoint using its analytic response and its
stopped vacuum. The receiving windows and source estimate are evaluated
on that endpoint at the supplied support-indexed cutoffs. -/
theorem physicalPacketFive_preparedCanonicalAt_of_s8MemberReadout
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {β : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord)
    (coordinates : SourceCriticalCoordinates)
    (hm : let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb
            ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 ≤
              ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    {H εP Buv rate c C₀ Cr s₀ : ℝ} {Nseed : ℕ}
    {r : Finset CoefficientRgEdge → ℝ}
    (stopRadius : Finset CoefficientRgEdge → ℝ) (hStopRadius : ∀ E, 0 < stopRadius E)
    (hShape : H ≤ S.H.val)
    (hWindows : S8NativeWindowsAt hb ξ i y sites (hm.trans_lt ENNReal.ofReal_lt_top) Nseed Buv rate) :
    let d := coefficientRgMovingScale S.Cd S.cd β
    let T : Packet8NativeTrajectoryAt hb ξ.property i.val d :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, coordinates⟩
    let D := rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
    ∀ (R : Packet10SectorStoppedNativeReadout T) (B : HmsosCanonicalAnalyticBulkResponse),
      B.C = Cr → B.s₀ = s₀ →
      (∀ E, (B.sourceFunctional E).radius = r E) →
      (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) →
      (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) →
      (∀ E, stopRadius E ≤ R.radius E ∧ stopRadius E < (R.response E).radius) →
      HmsosTunedBulkNormalizationAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
        i.val (R.size ∅) c C₀ (hmsosCanonicalBulkExponent D R.vacuum) →
      |hmsosCanonicalBulkExponent D R.vacuum - Real.log i.val.a -
        freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ εP →
      PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
        D R.vacuum (fun E => (R.response E).limit) R.radius R.error R.size S.H.val →
      let preparedRadius E := min (r E) (2 * stopRadius E)
      ∃ A : PacketFiveCanonicalPreparedAt windowsFilter hb ⟨ξ.val, F.range ξ.property⟩
          i.val H εP Buv rate Nseed (R.size ∅) c C₀ Cr s₀ preparedRadius,
        ∃ hd : A.d = d, (hd ▸ A.member) = T.toActiveCarrier ∧ A.κ = S.κ.val ∧ A.ρ = S.ρ ∧
          A.vacuum = R.vacuum ∧ A.HasWindows ∧ A.HasSourceEstimate R.error R.size := by
  intro d T D R B hC hs hr huv hShell hDisc hNorm hNear hSource preparedRadius
  have hPos E : 0 < preparedRadius E :=
    lt_min ((hr E) ▸ (B.sourceFunctional E).radius_pos) (mul_pos two_pos (hStopRadius E))
  have hLe E : preparedRadius E ≤ (B.sourceFunctional E).radius :=
    (show preparedRadius E ≤ r E from min_le_left ..).trans_eq (hr E).symm
  have hHalf E : preparedRadius E / 2 ≤ stopRadius E :=
    (div_le_iff₀ zero_lt_two).mpr (by
      rw [mul_comm]
      exact min_le_right ..)
  let response E : CoefficientRgFiniteSourceFunctional E := by
    let Φ := B.sourceFunctional E
    exact { Φ with
      radius := preparedRadius E
      radius_pos := hPos E
      smallerRadius := min Φ.smallerRadius (preparedRadius E / 2)
      smallerRadius_pos := lt_min Φ.smallerRadius_pos (half_pos (hPos E))
      smallerRadius_lt := (min_le_right ..).trans_lt (half_lt_self (hPos E))
      scale_summable := fun X hX => Φ.scale_summable X (hX.trans_le (hLe E))
      series_eq := fun X hX => Φ.series_eq X (hX.trans_le (hLe E))
      analytic := fun X hX => Φ.analytic X (hX.trans_le (hLe E))
      infrared_tail := fun X hX => Φ.infrared_tail X (hX.trans (min_le_left ..)) }
  let B' : HmsosCanonicalAnalyticBulkResponse := { B with sourceFunctional := response }
  have hUV E : (B.sourceFunctional E).ultraviolet = T.toActiveCarrier.uvSource (E := E) :=
    (huv E).trans (T.source_eq_toActiveCarrier.1 E)
  have hScale E j : (B.sourceFunctional E).scaleTerm j = T.toActiveCarrier.shellSource (E := E) j :=
    (hShell E j).trans (T.source_eq_toActiveCarrier.2 E j)
  have hLimit E (X : CoefficientRgFiniteSource E) (hX : ‖X‖ < r E) :
      (B.sourceFunctional E).limit X = T.toActiveCarrier.sourceLimit X := by
    rw [(B.sourceFunctional E).series_eq X ((hr E).symm ▸ hX), hUV E]
    change _ + (∑' j, (B.sourceFunctional E).scaleTerm j X) =
      _ + ∑' j, T.toActiveCarrier.shellSource j X
    simp only [hScale]
  let A : PacketFiveCanonicalPreparedAt windowsFilter hb ⟨ξ.val, F.range ξ.property⟩
      i.val H εP Buv rate Nseed (R.size ∅) c C₀ Cr s₀ preparedRadius :=
    ⟨d, T.toActiveCarrier, S.κ.val, S.ρ, S.κ.property.le, zero_lt_two.trans_le S.rho,
      R.vacuum, B', hC, hs, fun _ => rfl, hUV, hScale,
      (fun E X hX => hLimit E X (hX.trans_le (min_le_left ..))), by
        intro _ _ setup _
        have hExp := hmsosCanonicalBulkExponent_eq_of_tunedDispersion setup D R.vacuum
          (fun k _ => rgDressedFourierDispersion_projection _ k)
        rw [← hExp]
        exact ⟨hNorm, hNear⟩⟩
  refine ⟨A, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact A.hasWindows_of_s8NativeWindowsAt S hb ξ i y sites coordinates le_rfl hShape
      rfl rfl rfl hm (HEq.rfl) hWindows
  change PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β) i.val
    D R.vacuum (fun E => T.toActiveCarrier.sourceLimit (E := E)) (fun E => preparedRadius E / 2)
    R.error R.size H
  intro E U hU hUShape hUSize X hX twist hTwist hUnit
  have hXStop := hX.trans (hHalf E)
  have hStopped : (R.response E).limit X = T.toActiveCarrier.sourceLimit X := by
    rw [(R.response E).series_eq X (hXStop.trans_lt (hDisc E).2),
      (R.ultraviolet_eq E).trans (T.source_eq_toActiveCarrier.1 E)]
    change _ + (∑' j, (R.response E).scaleTerm j X) =
      _ + ∑' j, T.toActiveCarrier.shellSource j X
    simp only [fun j => (R.scaleTerm_eq E j).trans (T.source_eq_toActiveCarrier.2 E j)]
  simpa only [hStopped] using hSource E U hU (hUShape.trans hShape) hUSize X
    (hXStop.trans (hDisc E).1) twist hTwist hUnit

end TiltedIsing.Impl.RG.Packet3
