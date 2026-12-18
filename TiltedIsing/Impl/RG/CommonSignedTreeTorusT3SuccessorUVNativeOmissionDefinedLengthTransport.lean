-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionPhysicalOmissionInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthDomain
import Mathlib.Tactic

/-! # Physical chart-scale transport for every defined omitted-history length -/

public section

open Classical TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- A defined literal section length gives the small tuple carrier needed by the physical
chart-scale row estimate. This form does not require the history to lie in a window omission. -/
theorem uvSectionNativeHistory_chartScale_rowTransport_of_definedLength
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s₀ : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s₀ b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    {R κ' s' Cint Cgram κ s c₁ cΓ κ₀ κ₁ : ℝ}
    (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) R)
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' s' Cint Cgram)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y)
        (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κ s c₁ cΓ)
    (hs1 : s ≤ 1)
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
        ‖lastMode_compensatingJetCoefficient
          (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {ρ sc Abar t : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hAbar : 0 < Abar)
    (ht : t = ρ * Real.sqrt sc * Abar)
    (hr : d.receivingRadius ≠ 0)
    (hA : uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar)
    {k n : ℕ} (i : Fin (n + 2)) (h : UVNativeFieldHistory d.T k) {L : ℝ}
    (hLength : uvSectionNativeOmissionLength F d.hT 0 i h = some L) :
    ∃ q : UVSmallTupleCarrier F d.T k,
      uvSmallTupleToField q = h ∧ q.2.val.degree = n + 2 ∧
      uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h *
        ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) ≤
      uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius t d.frame (P.O d.i d.y)
        (fun j => uvSlotOfDegree n i j.2) ⟨k, q⟩ *
        ENNReal.ofReal (sc⁻¹ ^ 2 * Abar⁻¹) := by
  have hdegree : n + 2 = physicalT3OuterEmittedDegree h.val := by
    by_contra hne
    have hnone : (none : Option ℝ) = some L := by
      unfold uvSectionNativeOmissionLength at hLength
      rw [if_neg hne] at hLength
      exact hLength
    cases hnone
  have hFieldLength :
      uvSectionFieldLength F d.hT 0 (Equiv.swap i 0) h = some L := by
    simpa [uvSectionNativeOmissionLength, hdegree] using hLength
  obtain ⟨q, hqField⟩ := uvSectionFieldLength_dom_at_consumer_degree
    d.hT 0 (Equiv.swap i 0) h L hFieldLength hdegree.symm
  have hqDegree : q.2.val.degree = n + 2 := by
    have hfieldDegree := uvSmallTupleToField_degree q
    rw [hqField] at hfieldDegree
    omega
  refine ⟨q, hqField, hqDegree, ?_⟩
  rw [← hqField]
  exact uvSectionNativeHistoryAbsolutePinnedMass_mul_chartScale_le_smallCarrier
    F β d.ξ d.hT d.G d.frame (P.O d.i d.y) hR hC H hs1 hk0 hk1 hq
    d.nativeIx (P.cut d.i) (r := d.receivingRadius) hr q i ρ sc Abar t
    hρ hsc hAbar ht hA hqDegree

end TiltedIsing.Impl.RG.Packet3
