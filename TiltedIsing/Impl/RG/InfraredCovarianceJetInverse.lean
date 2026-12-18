-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceJetMajorant
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Uniform complex reciprocal jets in two variables

The derivative identity of a reciprocal is a triangular convolution identity.
This module turns that identity into a Gevrey-2 bound with explicit constants,
as needed on the common annulus in the proof of Lemma 5.18 [`lem:infrared-covariance`]. It does not assume a
reciprocal Gevrey estimate, nor assert the infrared node before the analytic
jet identity has been connected to the shell denominators.
-/

public section
namespace TiltedIsing.Impl.RG
open scoped BigOperators

/-- A complex two-coordinate inverse jet has uniform Gevrey-2 bounds.
The hypotheses describe the triangular Leibniz identity for a reciprocal;
no higher derivative of the reciprocal is bounded in a hypothesis. -/
theorem infraredJet_inverse_gevreyTwo_of_leibniz
    (d u : ℕ → ℕ → ℂ) (δ A B : ℝ)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hd : δ ≤ ‖d 0 0‖)
    (hdjet : ∀ a b, ‖d a b‖ ≤ A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
    (hzero : u 0 0 = (d 0 0)⁻¹)
    (hleibniz : ∀ a b, 0 < a + b → d 0 0 * u a b =
      -(∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        if i + j = 0 then 0 else
          (a.choose i : ℂ) * (b.choose j : ℂ) * d i j * u (a - i) (b - j))) :
    ∀ a b, ‖u a b‖ ≤ δ⁻¹ *
      (4 * B * (1 + δ⁻¹ * A)) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  have hdpos : 0 < ‖d 0 0‖ := hδ.trans_le hd
  have hdne : d 0 0 ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hinv : ‖(d 0 0)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hδ hd
  apply infraredJet_reciprocal_bound_of_recursion
    (fun a b => ‖u a b‖) A B δ⁻¹ δ⁻¹ (4 * B * (1 + δ⁻¹ * A))
    hA.le hB.le hδinv.le hδinv.le
  · positivity
  · nlinarith [mul_pos hδinv hA, hB]
  · nlinarith
  · simpa only [hzero] using hinv
  · intro a b hab
    let S : ℂ := ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i + j = 0 then 0 else
        (a.choose i : ℂ) * (b.choose j : ℂ) * d i j * u (a - i) (b - j)
    have hu : ‖u a b‖ ≤ δ⁻¹ * ‖S‖ := by
      have heq : u a b = (d 0 0)⁻¹ * (-S) := by
        rw [← hleibniz a b hab]
        simp only [inv_mul_cancel_left₀ hdne]
      rw [heq, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    have hsum : ‖S‖ ≤ A *
        ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          if i + j = 0 then 0 else
            (a.choose i : ℝ) * (b.choose j : ℝ) * B ^ (i + j) *
              (Nat.factorial (i + j) : ℝ) ^ 2 * ‖u (a - i) (b - j)‖ := by
      calc
        ‖S‖ ≤ ∑ i ∈ Finset.range (a + 1),
            ‖∑ j ∈ Finset.range (b + 1), if i + j = 0 then (0 : ℂ) else
              (a.choose i : ℂ) * (b.choose j : ℂ) * d i j * u (a - i) (b - j)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            ‖if i + j = 0 then (0 : ℂ) else
              (a.choose i : ℂ) * (b.choose j : ℂ) * d i j * u (a - i) (b - j)‖ :=
          Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            A * (if i + j = 0 then 0 else
              (a.choose i : ℝ) * (b.choose j : ℝ) * B ^ (i + j) *
                (Nat.factorial (i + j) : ℝ) ^ 2 * ‖u (a - i) (b - j)‖) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          split
          · simp
          · simp only [norm_mul, Complex.norm_natCast]
            have h := hdjet i j
            calc
              _ ≤ (a.choose i : ℝ) * (b.choose j : ℝ) *
                  (A * B ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2) *
                    ‖u (a - i) (b - j)‖ := by gcongr
              _ = _ := by ring
        _ = _ := by simp_rw [← Finset.mul_sum]
    calc
      ‖u a b‖ ≤ δ⁻¹ * ‖S‖ := hu
      _ ≤ δ⁻¹ * (A * _) := mul_le_mul_of_nonneg_left hsum hδinv.le
      _ = _ := by ring

end TiltedIsing.Impl.RG
