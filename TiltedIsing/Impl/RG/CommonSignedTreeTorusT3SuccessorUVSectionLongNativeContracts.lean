-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectedMarkovInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongMarkovMemberGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength
import Mathlib.Tactic

/-! # Same-member geometry, selector contracts, and long-window length inputs -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
  {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b}
  {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
  {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}

/-- The selected joint datum supplies the separation and positive slow-mode clauses on the same
cutoff and physical frame used by the long-native Markov estimate. -/
theorem uvSectionLongNativeGeometry_of_jointMember
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    6 * (P.cut d.i).cutoff.d.val <
        ‖liquidRootPlus (P.cut d.i).cutoff.weights - liquidRootMinus (P.cut d.i).cutoff.weights‖ ∧
      ∀ j, physicalTorusUVIntegratedDiagonal d.G (P.O d.i d.y) 0 j ≠ 0 →
        0 < torusFirstStepActualModeCutoff (P.cut d.i).cutoff d.G.twist (d.G.grid j).2⁻¹ := by
  have hO := uvSectionLongNativeFrameChart_of_binding P d.i d.G (P.O d.i d.y)
    d.y d.frame d.hFrameFamily d.hScale d.hStar d.hFrameMember
  exact uvPacketMember_longMarkov_geometry (Ξ := F.K) P d.i d.G d.frame d.hFrameFamily
    (P.O d.i d.y) hO

/-- The reserve needed by the all-orders estimate at the chart parameter carried by the selected
joint datum. currently exports the same inequality with the coefficient fixed to two. -/
@[expose] def UVSectionLongNativeChartReserve
    {s : {x : ℝ // 0 < x}} (ρ η v rate extBound : ℝ) : Prop :=
  η + 2 * ((ρ * Real.sqrt (s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) + 2 * v ≤ rate

/-- The same-member reserve and external-column contracts give the exact reserve at chart
parameter two and the external-column bound used by the all-orders profile. The reserve is stated
at two because that is the coefficient exported by the selector. -/
theorem uvSectionLongNativeReserveTwoAndExternalColumn_of_entry
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (pr extBound c₁ : ℝ)
    (hReserve : pr / 16 +
      2 * ((2 * Real.sqrt (s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4)
    (hColumn : ∀ (i : W.weights) (_z : DressedSourceParameter s.val b)
      (T : RGTorusShape) (twist : Fin 3 → ℂ),
      uvExternalL1 T (P.cut i) twist *
        uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound) :
    UVSectionLongNativeChartReserve (s := s) 2 (pr / 16) (pr / 32) (pr / 4) extBound ∧
    uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound := by
  exact ⟨hReserve, hColumn d.i d.y d.T d.G.twist⟩

/-- The unconditional consumer carrier length satisfies the domain and pinned-cut hypotheses of
the all-orders Markov theorem. On mismatched degrees it uses its fallback pin, while the physical
row vanishes by the consumer's degree check. -/
theorem uvSectionLongNativeConsumerLengthContracts
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (Rlong : ℝ) :
    (∀ k n (i : Fin (n + 2)) (h : UVNativeFieldHistory d.T k) L,
      uvSectionConsumerCarrierLength (F.D.slice β) d.hT 0 i h = some L →
        ∃ j : UVSmallTupleCarrier (F.D.slice β) d.T k,
          uvSmallTupleToField j = h) ∧
    (∀ k n (i : Fin (n + 2)) (j : UVSmallTupleCarrier (F.D.slice β) d.T k),
      (uvSectionConsumerCarrierLength (F.D.slice β) d.hT 0 i (uvSmallTupleToField j)).any
          (fun L => decide (Rlong ≤ L)) = true ↔
        Rlong ≤ j.2.val.regularLength (F.D.slice β) d.hT j.1 +
          ((uvSectionEmitterDistance d.T 0
            (j.2.val.emitter (uvSlotOfDegree n i j)).2) + 1)) := by
  constructor
  · intro k n i h L hL
    exact uvSectionConsumerCarrierLength_dom d.hT 0 i h hL
  · intro k n i j
    simpa only [add_assoc] using
      (uvSectionConsumerCarrierLength_cut_iff d.hT 0 i Rlong j)

end TiltedIsing.Impl.RG.Packet3
