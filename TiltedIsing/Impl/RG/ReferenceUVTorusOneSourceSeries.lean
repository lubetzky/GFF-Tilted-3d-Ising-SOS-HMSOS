-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceOrderRecurrence
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Summing the actual marked one-source equation -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The bare source, trace budget, and smoothed two-source budget
control the actual one-source quadratic mass and its positive coupling
orders. The order-zero coefficient is the bare source. -/
theorem referenceUV_torusOneSourceSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T Y : ℝ≥0∞)
    (hbare : referenceUV_torusOneSourceOrderMass 0 L hL M h n v κ ≤ B)
    (hTrace : (∑' r, γ^r*referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ) ≤ T)
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y)
    (hsmall : γ*128*Y ≤ 1/2) :
    let t (r : ℕ) := referenceUV_torusOneSourceOrderMass r L hL M h n v κ
    let D := 1024*ENNReal.ofReal C*T
    let U := 2*(B+γ*D)
    (∑' r, γ^r*t r) ≤ U ∧ (∑' r, γ^(r+1)*t (r+1)) ≤ γ*(D+128*U*Y) := by
  intro t D U
  let y (r : ℕ) := referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ
  let A := 1024*ENNReal.ofReal C
  let d (r : ℕ) := A*referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ
  have hD : (∑' r, γ^r*d r) ≤ D := by
    have he (r : ℕ) : γ^r*d r = A*(γ^r*referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ) := by
      unfold d
      ac_rfl
    simp_rw [he]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hTrace
  have hstep (r : ℕ) : t (r+1) ≤ d r+128*∑ k ∈ Finset.range (r+1), t k*y (r-k) :=
    referenceUV_torusOneSourceOrderMass_succ_le r L hL M h n hM v hv hev C hC hbound κ hκ
  have hhalf (X : ℝ≥0∞) : (1/2 : ℝ≥0∞)*(2*X) = X := by
    rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hB : B + γ*D + γ*128*(U*Y + 0*U) ≤ U := by
    have he : γ*128*(U*Y + 0*U) = (γ*128*Y)*U := by rw [zero_mul, add_zero]; ac_rfl
    rw [he]
    exact (add_le_add_right ((mul_le_mul' hsmall le_rfl).trans_eq (hhalf (B+γ*D))) _).trans_eq
      (two_mul _).symm
  have hTot : (∑' r, γ^r*t r) ≤ U := by
    refine referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence t (fun _ => 0) y d
      γ 128 B D 0 Y U hbare hD ?_ hY hB ?_
    · simp
    · intro r
      simpa only [zero_mul, Finset.sum_const_zero, add_zero] using hstep r
  refine ⟨hTot,?_⟩
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  have hCN : (∑ r ∈ Finset.range N, γ^r*(∑ k ∈ Finset.range (r+1), t k*y (r-k))) ≤ U*Y :=
    (referenceUV_weighted_truncated_convolution_le N γ t y).trans
      (mul_le_mul' ((ENNReal.sum_le_tsum _).trans hTot) ((ENNReal.sum_le_tsum _).trans hY))
  calc
    _ ≤ ∑ r ∈ Finset.range N, γ^(r+1)*(d r+128*∑ k ∈ Finset.range (r+1), t k*y (r-k)) :=
      Finset.sum_le_sum fun r _ => mul_le_mul' le_rfl (hstep r)
    _ = γ*((∑ r ∈ Finset.range N, γ^r*d r) +
        128*∑ r ∈ Finset.range N, γ^r*(∑ k ∈ Finset.range (r+1), t k*y (r-k))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ]
      ring
    _ ≤ _ := by
      rw [mul_assoc (128 : ℝ≥0∞)]
      exact mul_le_mul' le_rfl
        (add_le_add ((ENNReal.sum_le_tsum _).trans hD) (mul_le_mul' le_rfl hCN))

end TiltedIsing.Impl.RG
