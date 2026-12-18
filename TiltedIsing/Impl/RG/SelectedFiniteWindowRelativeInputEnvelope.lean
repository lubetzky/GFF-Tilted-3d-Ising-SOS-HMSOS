-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # A common word price from the signed input defect -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- An aligned input defect can be marked at any slot with a common
relative price. Its normalization consumes at most one input budget in
the weighted sum, including when the signed defect is zero on every
active word. -/
theorem finiteWindow_relativeInputEnvelope_of_weightedMass {I : Type*}
    (w U V e : I → ℝ≥0∞) {A D : ℝ≥0∞} (hA₀ : A ≠ 0) (hA : A < ⊤) (hD : D < ⊤)
    (hU : (∑' i, w i * U i) ≤ A) (hV : (∑' i, w i * V i) ≤ A)
    (he : (∑' i, w i * e i) ≤ D) :
    ∃ M : I → ℝ≥0∞, (∑' i, w i * M i) ≤ 3*A ∧
      ∀ i, w i ≠ 0 → M i < ⊤ ∧ U i ≤ M i ∧ V i ≤ M i ∧ e i ≤ (D*A⁻¹)*M i := by
  classical
  let M (i : I) := U i + V i + (A*D⁻¹)*e i
  have hCancel : (A*D⁻¹)*D ≤ A := by
    by_cases hD₀ : D = 0
    · simp [hD₀]
    · rw [mul_assoc, ENNReal.inv_mul_cancel hD₀ hD.ne, mul_one]
  have hMass : (∑' i, w i * M i) ≤ 3*A := by
    calc
      _ = (∑' i, w i * U i) + (∑' i, w i * V i) +
          (A*D⁻¹)*(∑' i, w i * e i) := by
        simp only [M, mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        congr 1
        apply tsum_congr
        intro i
        ac_rfl
      _ ≤ A + A + A := add_le_add (add_le_add hU hV)
        ((mul_le_mul' le_rfl he).trans hCancel)
      _ = _ := by rw [show (3 : ℝ≥0∞) = 1+1+1 by norm_num, add_mul, add_mul, one_mul]
  refine ⟨M, hMass, fun i hw => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ENNReal.lt_top_of_mul_ne_top_right
      (((ENNReal.le_tsum (f := fun i => w i*M i) i).trans hMass).trans_lt
        (ENNReal.mul_lt_top (by norm_num) hA)).ne hw
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · by_cases hD₀ : D = 0
    · have hZero : w i * e i = 0 := nonpos_iff_eq_zero.mp
        (((ENNReal.le_tsum (f := fun i => w i*e i) i).trans he).trans_eq hD₀)
      rcases mul_eq_zero.mp hZero with h | h
      · exact (hw h).elim
      · simp [h]
    · have hInv : (D*A⁻¹)*(A*D⁻¹) = 1 := by
        rw [mul_assoc D, ← mul_assoc A⁻¹, ENNReal.inv_mul_cancel hA₀ hA.ne, one_mul,
          ENNReal.mul_inv_cancel hD₀ hD.ne]
      calc
        e i = (D*A⁻¹)*((A*D⁻¹)*e i) := by rw [← mul_assoc, hInv, one_mul]
        _ ≤ (D*A⁻¹)*M i := mul_le_mul' le_rfl le_add_self

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
