-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarDerivative
public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarFree
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Summation of the tested quadratic cutoff recurrence -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- An estimate for the actual unsmoothed two-source cutoff difference
in the norm of all translates and reflections of a fixed test. -/
theorem referenceUV_torusTestedScalarDifferenceSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (hn : h+(n:ℤ) ≤ M) (hp : h+(p:ℤ) ≤ M)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hF : Continuous F)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hpot : ∀ z, ‖v z‖ ≤ C)
    (K : ℝ≥0∞) (hK : ∀ z, ‖F z‖ₑ ≤ K) (κ : ℝ) (hκ : 0 ≤ κ)
    (γ B₀ T Y A D : ℝ≥0∞)
    (h₀ : referenceUV_torusTestedScalarDifferenceOrderMass 0 L hL M h n p v F ≤ B₀)
    (hTrace : (∑' r, γ^r*referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ) ≤ T)
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y)
    (hA : (∑' r, γ^r*referenceUV_torusTestedScalarOrderMass r L hL M h p v F) ≤ A)
    (hD : (∑' r, γ^r*referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h n p v hv κ) ≤ D)
    (hsmall : γ*64*Y ≤ 1/2) :
    (∑' r, γ^r*referenceUV_torusTestedScalarDifferenceOrderMass r L hL M h n p v F) ≤
      2*(B₀+γ*((9*ENNReal.ofReal C*K)*T+64*(A*D))) := by
  let d (k : ℕ) := referenceUV_torusTestedScalarDifferenceOrderMass k L hL M h n p v F
  let x (k : ℕ) := referenceUV_torusTestedScalarOrderMass k L hL M h p v F
  let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
  let e (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
  let t (k : ℕ) := referenceUV_torusScalarTraceDifferenceOrderMass k L hL M h n p v κ
  let b := 9*ENNReal.ofReal C*K
  let P (r : ℕ) := ∑ k ∈ Finset.range (r+1), x k*e (r-k)
  let S (r : ℕ) := b*t r+64*P r
  let B := b*T+64*(A*D)
  let U := 2*(B₀+γ*B)
  have hS : (∑' r, γ^r*S r) ≤ B := by
    have he (r : ℕ) : γ^r*S r = b*(γ^r*t r)+64*(γ^r*P r) := by unfold S; ring
    simp only [he, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul' le_rfl hTrace) (mul_le_mul' le_rfl
      (referenceUV_weighted_convolution_tsum_le γ x e A D hA hD))
  have hU : B₀+γ*B+γ*64*(U*Y+0*U) ≤ U := by
    have he : γ*64*(U*Y+0*U) = (γ*64*Y)*U := by rw [zero_mul, add_zero]; ac_rfl
    have hf : (1/2 : ℝ≥0∞)*U = B₀+γ*B := by
      unfold U
      rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [he]
    exact (add_le_add_right ((mul_le_mul' hsmall le_rfl).trans_eq hf) _).trans_eq (two_mul _).symm
  refine referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence d (fun _ => 0) y S
    γ 64 B₀ B 0 Y U h₀ hS (by simp) hY hU ?_
  intro r
  have H := referenceUV_torusTestedScalarDifferenceOrderMass_succ_le r L hL M h n p hn hp
    v F hv hF hev C hC hpot K hK κ hκ
  dsimp only at H
  rw [Finset.sum_add_distrib, mul_add] at H
  simpa [S, P, b, add_assoc, add_comm, add_left_comm] using H

end TiltedIsing.Impl.RG
