-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeCutoff
import Mathlib.Tactic

/-! # Bubble cutoff bounds at a prescribed spatial exponent -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The cutoff difference keeps its uniform bound at any smaller nonnegative exponent. -/
theorem nativeUVC3TopBubbleDifference_weightedMoment_le_of_exponent
    (ω : Bool) (κ : ℝ) (hκ : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le ω).choose) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L)
      (t t' : NativeUVC3TopDilation) (h M M' : ℕ), 1 ≤ L → h ≤ M → M ≤ M' →
      (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), referenceUV_bubbleWeight κ x *
        ‖nativeUVC3TopBubble L hL t' h M' ω x - nativeUVC3TopBubble L hL t h M ω x‖) ≤
        C * (1/4 : ℝ)^M := by
  obtain ⟨C, _, hC, H⟩ := (nativeUVC3TopBubbleDifference_weightedMoment_le ω).choose_spec
  refine ⟨C, hC, ?_⟩
  intro L hL t t' h M M' hL₁ hh hMM'
  let k := (nativeUVC3TopBubbleDifference_weightedMoment_le ω).choose
  let E := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let d := fun x => ‖nativeUVC3TopBubble L hL t' h M' ω x -
    nativeUVC3TopBubble L hL t h M ω x‖
  have hd : Continuous d := ((nativeUVC3TopBubble_continuous L hL t' h M' ω).sub
    (nativeUVC3TopBubble_continuous L hL t h M ω)).norm
  have hw (a : ℝ) : Continuous (referenceUV_bubbleWeight a) := by
    unfold referenceUV_bubbleWeight
    fun_prop
  have hi (a : ℝ) : IntegrableOn (fun x => referenceUV_bubbleWeight a x * d x) E :=
    ((hw a).mul hd).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply (setIntegral_mono_on (hi κ) (hi k) measurableSet_closedBall ?_).trans
    (H L hL t t' h M M' hL₁ hh hMM')
  intro x _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold referenceUV_bubbleWeight
  gcongr

/-- Smoothing the free cutoff difference at the same prescribed rate. -/
theorem nativeUVC3TopBubbleDifference_smoothed_le_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0)
    (ω : Bool) (κ : ℝ) (hκ : 0 ≤ κ)
    (hκ' : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le ω).choose) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ) (hw : w ∈ K)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
      (t t' : NativeUVC3TopDilation) (h M M' : ℕ), 1 ≤ L → h ≤ M → M ≤ M' →
      let V := nativeUVTorusPotential L w hL (hpos hw)
      let B := nativeUVC3TopBubble L hL t' h M' ω - nativeUVC3TopBubble L hL t h M ω
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖referenceUV_smoothBubble L V B z‖ₑ) ≤
        ENNReal.ofReal (C * (1/4 : ℝ)^M) := by
  obtain ⟨C, hC, H⟩ := nativeUVC3TopBubbleDifference_weightedMoment_le_of_exponent ω κ hκ'
  obtain ⟨D, hD, J⟩ := nativeUVC3TopBubbleDifference_smoothing_le K hK hpos κ hκ
  refine ⟨(D+1)*C, by positivity, ?_⟩
  intro w hw L _ hL t t' h M M' hL₁ hh hMM' V B
  refine (J w hw L hL hL₁ t t' h M M' ω).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ D+1)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
    (ENNReal.ofReal_le_ofReal (H L hL t t' h M M' hL₁ hh hMM'))

end TiltedIsing.Impl.Reference
