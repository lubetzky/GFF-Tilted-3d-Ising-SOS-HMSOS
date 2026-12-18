-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularScalarOrderMass
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Summing the scalar half-variance equations -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The half-smoothed equation is linear in its own cutoff difference.
The term with the full-smoothed difference is a summable forcing. -/
theorem packet7C3Scalar_halfDifferenceSeries_le_of_fullDifference
    (d x y e t : ℕ → ℝ≥0∞) (γ B X Y E T : ℝ≥0∞)
    (hB : d 0 ≤ B) (hX : (∑' r, γ^r*x r) ≤ X)
    (hY : (∑' r, γ^r*y r) ≤ Y) (hE : (∑' r, γ^r*e r) ≤ E)
    (hT : (∑' r, γ^r*t r) ≤ T) (hsmall : γ*64*Y ≤ 1/2)
    (hstep : ∀ r, d (r+1) ≤ t r + 64 * (∑ k ∈ Finset.range (r+1),
      (d k*y (r-k) + x k*e (r-k)))) :
    (∑' r, γ^r*d r) ≤ 2*(B+γ*(T+64*(X*E))) := by
  let V r := ∑ k ∈ Finset.range (r+1), x k*e (r-k)
  let F r := t r + 64*V r
  let D := T+64*(X*E)
  let K := 2*(B+γ*D)
  have hF : (∑' r, γ^r*F r) ≤ D := by
    have h (r : ℕ) : γ^r*F r = γ^r*t r + 64*(γ^r*V r) := by unfold F; ring
    simp_rw [h]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add hT (mul_le_mul' le_rfl (referenceUV_weighted_convolution_tsum_le γ x e X E hX hE))
  have hK : B + γ*D + γ*64*(K*Y + 0*K) ≤ K := by
    rw [zero_mul, add_zero, show γ*64*(K*Y) = (γ*64*Y)*K by ring]
    have hhalf : (1/2 : ℝ≥0∞)*K = B+γ*D := by
      unfold K
      rw [← mul_assoc, div_eq_mul_inv, one_mul,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact (add_le_add le_rfl ((mul_le_mul' hsmall le_rfl).trans_eq hhalf)).trans_eq
      (two_mul (B+γ*D)).symm
  refine referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence d (fun _ => 0) y F
    γ 64 B D 0 Y K hB hF (by simp) hY hK ?_
  intro r
  have hh := hstep r
  rw [Finset.sum_add_distrib] at hh
  rw [mul_add] at hh
  change d (r+1) ≤ F r + 64 * ((∑ k ∈ Finset.range (r+1), d k*y (r-k)) +
    ∑ k ∈ Finset.range (r+1), 0*d (r-k))
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  exact hh.trans_eq (by unfold F V; ac_rfl)

/-- The raw scalar cutoff difference at positive coupling orders is controlled
by the half-smoothed free inputs, the smoothed series and the four-source
trace. The same radius works for the half-smoothed and raw bounds. -/
theorem nativeUVC3TopScalar_positiveSeriesDifference_le_of_smoothedBudgets
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (hu : Continuous (nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))))
    (heu : ∀ z, nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) (-z) =
      nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B Bδ Y₀ E T₀ Tδ : ℝ≥0∞) :
    let v := nativeUVTorusPotential L width hL hw
    let u := nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))
    let Q := packet7C3ScalarEdgeMass L κ ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ u)
    let H := nativeUVC3TopSmoothedScalarMass L κ u hu
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let R := fun U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ =>
      packet7C3ScalarEdgeMass L κ (U.map (referenceUV_torusScalarDisplacement L))
    let μ := nativeUVC3TopTwoSourceDifferenceOrderMass L width hL hw
    let abs A t n := μ A t ⟨1, by norm_num⟩ h n h
    let diff A := μ A top top' h M M'
    let F := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw
    let c := 576 * ENNReal.ofReal C
    let X := 2*(B+γ*(c*T₀*Q))
    let D := 2*(Bδ+γ*(c*Tδ*Q+64*(X*E)))
    abs H top M 0 ≤ B → abs H top' M' 0 ≤ B → diff H 0 ≤ Bδ →
    (∑' r, γ^r*abs Y top M r) ≤ Y₀ → (∑' r, γ^r*abs Y top' M' r) ≤ Y₀ →
    (∑' r, γ^r*diff Y r) ≤ E →
    (∑' r, γ^r*F top ⟨1, by norm_num⟩ h M h κ r) ≤ T₀ →
    (∑' r, γ^r*F top' ⟨1, by norm_num⟩ h M' h κ r) ≤ T₀ →
    (∑' r, γ^r*F top top' h M M' κ r) ≤ Tδ →
    γ*64*Y₀ ≤ 1/2 →
    (∑' r, γ^r * diff H r) ≤ D ∧
      (∑' r, γ^(r+1) * diff R (r+1)) ≤ γ*(c*Tδ+64*(D*X+X*D)) := by
  intro v u Q H Y R μ abs diff F c X D hB hB' hBδ hY hY' hE hT hT' hTδ hsmall
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hzero (r : ℕ) : abs H unit h r = 0 := by
    change μ H unit unit h h h r = 0
    simp [μ, nativeUVC3TopTwoSourceDifferenceOrderMass, H, nativeUVC3TopSmoothedScalarMass,
      VectorMeasure.variation_zero]
  have htrace (A : ℝ≥0∞) (s : ℕ → ℝ≥0∞) (hA : (∑' r, γ^r*s r) ≤ A) :
      (∑' r, γ^r*(c*s r*Q)) ≤ c*A*Q := by
    simp_rw [show ∀ r, γ^r*(c*s r*Q) = c*Q*(γ^r*s r) by intro r; ring]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl hA).trans_eq (by ring)
  have absolute t n (hn : h ≤ n+1) (h₀ : abs H t n 0 ≤ B)
      (hA : (∑' r, γ^r*abs Y t n r) ≤ Y₀)
      (hF : (∑' r, γ^r*F t unit h n h κ r) ≤ T₀) :
      (∑' r, γ^r*abs H t n r) ≤ X := by
    have J := packet7C3Scalar_halfDifferenceSeries_le_of_fullDifference
      (abs H t n) (fun _ => 0) (abs Y t n) (abs Y t n) (fun r => c*F t unit h n h κ r*Q)
      γ B 0 Y₀ Y₀ (c*T₀*Q) h₀ (by simp) hA hA (htrace T₀ _ hF) hsmall (fun r => by
        have H' := (nativeUVC3TopTwoSource_halfVarianceOrderMass_succ_le r L width hL hw hside
          t unit h n h hn (Nat.le_succ _) hv hev hu heu C hC hbound κ hκ).2
        change abs H t n (r+1) ≤ c*F t unit h n h κ r*Q + 64*(∑ k ∈ Finset.range (r+1),
          (abs H t n k * abs Y t n (r-k) + abs H unit h k * abs Y t n (r-k))) at H'
        simpa only [hzero] using H')
    simpa only [zero_mul, mul_zero, add_zero, X] using J
  have hx := absolute top M hh hB hY hT
  have hx' := absolute top' M' hh' hB' hY' hT'
  have hstep r := nativeUVC3TopTwoSource_halfVarianceOrderMass_succ_le r L width hL hw hside
    top top' h M M' hh hh' hv hev hu heu C hC hbound κ hκ
  have hd : (∑' r, γ^r*diff H r) ≤ D :=
    packet7C3Scalar_halfDifferenceSeries_le_of_fullDifference
      (diff H) (abs H top' M') (abs Y top M) (diff Y) (fun r => c*F top top' h M M' κ r*Q)
      γ Bδ X Y₀ E (c*Tδ*Q) hBδ hx' hY hE (htrace Tδ _ hTδ) hsmall (fun r => (hstep r).2)
  refine ⟨hd, packet7C3Scalar_positiveDifferenceSeries_le_of_halfVariance
    (diff R) (abs H top M) (abs H top' M') (diff H) (fun r => c*F top top' h M M' κ r)
    γ X X D (c*Tδ) hx hx' hd ?_ (fun r => (hstep r).1)⟩
  simp_rw [show ∀ r, γ^r*(c*F top top' h M M' κ r) = c*(γ^r*F top top' h M M' κ r) by intro r; ring]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl hTδ

end TiltedIsing.Impl.Reference
