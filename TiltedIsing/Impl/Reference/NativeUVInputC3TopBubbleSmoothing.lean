-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
public import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Gaussian smoothing of signed C.3 bubble differences at compact widths -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- At every width in the compact set, the Gaussian-smoothed difference
of two signed free bubbles is controlled by their weighted second moment.
The lower scale is common and the upper cutoffs can have different real
dilations. The constant precedes all cutoffs, widths and periods. -/
theorem nativeUVC3TopBubbleDifference_smoothing_le
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (t t' : NativeUVC3TopDilation) (h : ℤ) (M M' : ℕ) (χ : Bool),
      let B := nativeUVC3TopBubble L hL t' h M' χ - nativeUVC3TopBubble L hL t h M χ
      let V := nativeUVTorusPotential L w hL (hpos hw)
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖referenceUV_smoothBubble L V B z‖ₑ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ x in Metric.closedBall 0 (L/2),
          referenceUV_bubbleWeight κ x * ‖B x‖) := by
  obtain ⟨_, _, C, _, _, hC, H⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ
  refine ⟨C, hC, fun w hw L _ hL hL₁ t t' h M M' χ => ?_⟩
  intro B V
  have hv := H w hw L hL hL₁
  obtain ⟨hcd, D, hDm, hd, hMass⟩ := hv.hessian
  let U := nativeUVC3TopBubble L hL t' h M' χ
  let W := nativeUVC3TopBubble L hL t h M χ
  have hU : Continuous U := nativeUVC3TopBubble_continuous L hL t' h M' χ
  have hW : Continuous W := nativeUVC3TopBubble_continuous L hL t h M χ
  let E := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  have hiU : IntegrableOn U E := hU.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hiW : IntegrableOn W E := hW.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h₀ : (∫ x in E, B x) = 0 := by
    change (∫ x in E, U x - W x) = _
    rw [integral_sub hiU hiW, nativeUVC3TopBubble_integral_zero, nativeUVC3TopBubble_integral_zero, sub_zero]
  have h₁ (a : (ℝ × ℝ) →L[ℝ] ℂ) : (∫ x in E, a x * B x) = 0 := by
    have hiU' : IntegrableOn (fun x => a x * U x) E :=
      (a.continuous.mul hU).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hiW' : IntegrableOn (fun x => a x * W x) E :=
      (a.continuous.mul hW).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    change (∫ x in E, a x * (U x - W x)) = _
    simp_rw [mul_sub]
    rw [integral_sub hiU' hiW', nativeUVC3TopBubble_firstMoment_zero,
      nativeUVC3TopBubble_firstMoment_zero, sub_zero]
  exact (referenceUV_smoothBubble_weightedMass_of_moments L κ hκ V hv.continuous B
    (hU.sub hW) h₀ h₁ hcd D hDm hd).trans (mul_le_mul' hMass le_rfl)

end TiltedIsing.Impl.Reference
