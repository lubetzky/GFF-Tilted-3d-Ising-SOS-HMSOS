-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLegNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeWindow
import Mathlib.Tactic

/-! # The pinned absolute mass of one native field row

For a native field history `h` of emitted degree `d` and a slot `i₀`, the sum over the receiving
words with the receiving site of `i₀` at the origin of the modulus of the row
`uvNativeFieldHistoryRow` (the BBF factor of `h` times the product of the receiving coefficients of
its emitting slots) is at most `‖b(h)‖` times the normalized pinned leg of the emitting vertex of
`i₀` times `(‖F‖₁ · 2Λ)^{d-1}`. The row vanishes at every other degree. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Z[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The row of a native field history vanishes unless the degree matches. -/
theorem uvNativeFieldHistoryRow_eq_zero_of_ne
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (hd : d ≠ physicalT3OuterEmittedDegree h.val)
    (α : Fin d → JetLeg) (x : Fin d → Z[T]) :
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x = 0 := by
  unfold uvNativeFieldHistoryRow
  simp only [hd, dite_false]

/-- At a matching degree the row is the BBF factor times the receiving coefficients. -/
theorem uvNativeFieldHistoryRow_of_eq
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val)
    (α : Fin d → JetLeg) (x : Fin d → Z[T]) :
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x =
      physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 *
        ∏ i, uvNativeFieldHistoryReceiving G frame O ix cut r (physicalT3OuterEmittingLabel h.val i)
          (α (Fin.cast e.symm i), x (Fin.cast e.symm i)) := by
  unfold uvNativeFieldHistoryRow
  exact dif_pos e

/-- At the emitted degree the row is the BBF factor times the receiving coefficients. -/
theorem uvNativeFieldHistoryRow_self
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (h : UVNativeFieldHistory T k)
    (α : Fin (physicalT3OuterEmittedDegree h.val) → JetLeg)
    (x : Fin (physicalT3OuterEmittedDegree h.val) → Z[T]) :
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x =
      physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 *
        ∏ i, uvNativeFieldHistoryReceiving G frame O ix cut r (physicalT3OuterEmittingLabel h.val i)
          (α i, x i) :=
  uvNativeFieldHistoryRow_of_eq F β ξ hT G frame O ix cut r h rfl α x

/-- The pinned sum of the modulus of a scalar times a product. -/
theorem uvPinned_norm_mul_sum {β : Type*} [Fintype β] {d : ℕ} (b : ℂ) (f : Fin d → β → ℂ)
    (i₀ : Fin d) (pin : β → Prop) [DecidablePred pin] :
    ∑ z : Fin d → β, (if pin (z i₀) then ‖b * ∏ i, f i (z i)‖ else 0) =
      ‖b‖ * ∑ z : Fin d → β, (if pin (z i₀) then ∏ i, ‖f i (z i)‖ else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : pin (z i₀)
  · rw [if_pos hz, if_pos hz, norm_mul, norm_prod]
  · rw [if_neg hz, if_neg hz, mul_zero]

/-- The pinned absolute mass of one native field row. -/
theorem uvNativeFieldHistoryRow_pinned_le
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
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {k : ℕ} (h : UVNativeFieldHistory T k) {d : ℕ} (e : d = physicalT3OuterEmittedDegree h.val)
    (i₀ : Fin d) :
    (∑ z : Fin d → JetLeg × Z[T], if (z i₀).2 = 0 then
        ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h (fun i => (z i).1) (fun i => (z i).2)‖
      else 0) ≤
      ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0‖ *
        ((uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel h.val (Fin.cast e i₀)) /
            uvSlotKappa T (physicalT3OuterEmittingLabel h.val (Fin.cast e i₀)).2) *
          (uvExternalL1 T cut G.twist *
            (2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
              (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹))) ^ (d - 1)) := by
  subst e
  have hp := uvNativeHistory_pinnedProduct_le G S O hR hC H hs1 hk0 hk1 hq ix cut hr h.val i₀
  have main : ∀ b : ℂ, (∀ z : Fin (physicalT3OuterEmittedDegree h.val) → JetLeg × Z[T],
      uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h (fun i => (z i).1) (fun i => (z i).2) =
        b * ∏ i, uvNativeFieldHistoryReceiving G S O ix cut r
          (physicalT3OuterEmittingLabel h.val i) (z i)) →
      (∑ z : Fin (physicalT3OuterEmittedDegree h.val) → JetLeg × Z[T], if (z i₀).2 = 0 then
        ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r h (fun i => (z i).1) (fun i => (z i).2)‖
        else 0) ≤ ‖b‖ * ((uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel h.val i₀) /
            uvSlotKappa T (physicalT3OuterEmittingLabel h.val i₀).2) *
          (uvExternalL1 T cut G.twist *
            (2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
              (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹))) ^
            (physicalT3OuterEmittedDegree h.val - 1)) := by
    intro b hb
    calc _ = ∑ z : Fin (physicalT3OuterEmittedDegree h.val) → JetLeg × Z[T], if (z i₀).2 = 0 then
          ‖b * ∏ i, uvNativeFieldHistoryReceiving G S O ix cut r
            (physicalT3OuterEmittingLabel h.val i) (z i)‖ else 0 := by
          exact Finset.sum_congr rfl fun z _ =>
            if_congr Iff.rfl (congrArg (fun w : ℂ => ‖w‖) (hb z)) rfl
      _ = _ := uvPinned_norm_mul_sum (β := JetLeg × Z[T]) b
            (fun i w => uvNativeFieldHistoryReceiving G S O ix cut r
              (physicalT3OuterEmittingLabel h.val i) w) i₀ (fun w => w.2 = 0)
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  exact main _ fun z => uvNativeFieldHistoryRow_self F β ξ hT G S O ix cut r h
    (fun i => (z i).1) (fun i => (z i).2)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
