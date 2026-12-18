-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionHistoryContactLimit

/-! # Signed comparison of moving contact tests -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A signed moving test can be compared in two terms. The incoming
variation prices the finite-period test and the common tail prices the change
of test on the plane. -/
theorem vectorMeasure_movingTest_sub_tendsto_of_envelopes
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    (U V : ι → VectorMeasure X ℂ) (F : ι → X → ℂ) (G : X → ℂ)
    (w : ι → X → ℝ≥0∞) (v : X → ℝ≥0∞) (S : ι → Set X)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hF : ∀ᶠ i in l, (U i).Integrable (F i) ∧ (V i).Integrable (F i) ∧ (V i).Integrable G)
    (hS : ∀ i, MeasurableSet (S i))
    (hw : ∀ i x, ‖F i x‖ₑ ≤ C * w i x)
    (hv : ∀ i x, ‖F i x - G x‖ₑ ≤ C * v x)
    (hvMeas : Measurable v) (hwMeas : ∀ i, Measurable (w i))
    (hEq : ∀ i x, x ∈ S i → F i x = G x)
    (hVar : Tendsto (fun i => ∫⁻ x, w i x ∂(U i - V i).variation) l (𝓝 0))
    (hTail : Tendsto (fun i => ∫⁻ x in (S i)ᶜ, v x ∂(V i).variation) l (𝓝 0)) :
    Tendsto (fun i =>
      (∫ᵛ x, F i x ∂[ContinuousLinearMap.mul ℝ ℂ; U i]) -
        (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; V i])) l (𝓝 0) := by
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  have hUpper := (ENNReal.Tendsto.const_mul (a := C) hVar (Or.inr hC)).add
    (ENNReal.Tendsto.const_mul (a := C) hTail (Or.inr hC))
  simp only [mul_zero, add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hF] with i hi
  let B := ContinuousLinearMap.mul ℝ ℂ
  let a := ∫ᵛ x, F i x ∂[B; U i - V i]
  let b := ∫ᵛ x, (F i x - G x) ∂[B; V i]
  have hsplit :
      (∫ᵛ x, F i x ∂[B; U i]) - (∫ᵛ x, G x ∂[B; V i]) = a + b := by
    dsimp only [a, b]
    rw [VectorMeasure.integral_sub_vectorMeasure hi.1 hi.2.1,
      VectorMeasure.integral_fun_sub hi.2.1 hi.2.2]
    abel
  have hBound : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le _ _)
  change ‖(∫ᵛ x, F i x ∂[B; U i]) - (∫ᵛ x, G x ∂[B; V i])‖ₑ ≤ _
  rw [hsplit]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
    refine (mul_le_mul' hBound (lintegral_mono (hw i))).trans ?_
    rw [one_mul, lintegral_const_mul _ (hwMeas i)]
  · refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
    have hPoint (x : X) : ‖F i x - G x‖ₑ ≤ (S i)ᶜ.indicator (fun x => C * v x) x := by
      by_cases hx : x ∈ S i
      · simp [hx, hEq i x hx]
      · rw [indicator_of_mem (mem_compl hx)]
        exact hv i x
    refine (mul_le_mul' hBound (lintegral_mono hPoint)).trans ?_
    rw [one_mul, lintegral_indicator (hS i).compl, lintegral_const_mul _ hvMeas]

end TiltedIsing.Impl.Reference.Packet7R1
