-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeExceptionalBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowPinned
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVEmitterLabel
import Mathlib.Tactic

/-! # Convert pinned real row estimates to unrestricted history masses -/

public section

open Classical
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Convert a real pinned-row estimate to the unrestricted ENNReal history mass. -/
theorem uvSectionNativeHistoryAbsolutePinnedMass_le_of_rowBound
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory T k)
    (C L X : ℝ)
    (hrow : (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
      ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h
        (fun j => (z j).1) (fun j => (z j).2)‖ else 0) ≤ C * (L * X)) :
    uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h ≤
      ENNReal.ofReal (C * (L * X)) := by
  unfold uvSectionNativeHistoryAbsolutePinnedMass
  calc
    _ = ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T],
        if (z i).2 = 0 then
          ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h
            (fun j => (z j).1) (fun j => (z j).2)‖ else 0) := rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hrow

/-- The pinned physical row estimate applies to every native history, including histories outside
the small-tuple long-window carrier. -/
theorem uvSectionNativeHistoryAbsolutePinnedMass_le_of_nativePinnedRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory T k)
    (hdegree : physicalT3OuterEmittedDegree h.val = n+2) :
    uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h ≤
      ENNReal.ofReal
        (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖ *
        ((uvPinnedLeg G S O ix cut r
            (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)) /
          uvSlotKappa T
            (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)).2) *
          (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁)^(n+1))) := by
  have hrow := uvNativeFieldHistoryRow_pinned_le F β ξ hT G S O hR hC H hs1
    hk0 hk1 hq ix cut hr h (d := n+2) hdegree.symm i
  apply uvSectionNativeHistoryAbsolutePinnedMass_le_of_rowBound F β ξ hT G S O
    ix cut r i h
    (‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖)
    (uvPinnedLeg G S O ix cut r
      (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)) /
      uvSlotKappa T
        (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)).2)
    ((uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁)^(n+1))
  simpa [uvReceivingColumnConst] using hrow

end TiltedIsing.Impl.RG.Packet3
