-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TiltedIsing.Impl.Reference.ContinuumReceivingMeasureSum

/-! # Bounded reads of signed receiving words -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference.Packet7R1

/-- Setwise reconstruction of a receiving word with finite total history
variation gives the signed sum against each bounded measurable read. -/
theorem receivingWord_hasSum_integral_of_setwise
    {I X : Type*} [Countable I] [MeasurableSpace X]
    (row : I → VectorMeasure X ℂ) (v : VectorMeasure X ℂ)
    (h : (∑' i, (row i).variation univ) ≠ ⊤)
    (hs : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (F : X → ℂ) (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    HasSum (fun i => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; row i])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; v]) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat I
  let rows : ℕ → VectorMeasure X ℂ := Function.extend e row 0
  have hExtend {Y : Type} [Zero Y] (φ : VectorMeasure X ℂ → Y) (hφ : φ 0 = 0) :
      (fun n => φ (rows n)) = Function.extend e (fun i => φ (row i)) 0 := by
    funext n
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      simp only [rows, he.extend_apply]
    · simp [rows, Function.extend_apply', hn, hφ]
  have hm := hExtend (fun u => u.variation univ) (by simp)
  have hfin : (∑' n, (rows n).variation univ) ≠ ⊤ := by
    rw [hm, ((hasSum_extend_zero he).2 ENNReal.summable.hasSum).tsum_eq]
    exact h
  have hv : referenceUV_sumCoefficients rows hfin = v := by
    ext E hE
    change (∑' n, rows n E) = v E
    rw [hExtend (fun u => u E) (by simp)]
    exact ((hasSum_extend_zero he).2 (hs E hE)).tsum_eq
  let test (u : VectorMeasure X ℂ) := ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; u]
  have hsum : HasSum (fun n => test (rows n)) (test v) := by
    simpa only [hv] using hasSum_receivingMeasureSum_integral rows hfin F hF hC
  rw [hExtend test (by simp [test])] at hsum
  exact (hasSum_extend_zero he).1 hsum

end TiltedIsing.Impl.RG
