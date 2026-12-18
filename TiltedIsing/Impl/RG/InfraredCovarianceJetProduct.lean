-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceRescaledJets
import Mathlib.Tactic

/-! # Gevrey closure for actual coordinate jets -/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

private theorem infrared_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      n + 1 + 1 ≤ 2 * (n + 1) := by omega
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

/-- Multiplication preserves factorial-square coordinate bounds, with an
explicit radius independent of the derivative orders. -/
theorem shellMultiPartial_mul_gevreyTwo_bound
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (x : ℝ × ℝ) (hx : x ∈ U) (A B R : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hfjet : ∀ a b, ‖shellMultiPartial f (a, b) x‖ ≤
      A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
    (hgjet : ∀ a b, ‖shellMultiPartial g (a, b) x‖ ≤
      B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) (a b : ℕ) :
    ‖shellMultiPartial (fun y => f y * g y) (a, b) x‖ ≤
      (A * B) * (2 * R) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  rw [shellMultiPartial_mul a b hU hf hg x hx]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (a + 1))
      (j : ℕ) (hj : j ∈ Finset.range (b + 1)) :
      ‖(a.choose i : ℂ) * (b.choose j : ℂ) * shellMultiPartial f (i, j) x *
          shellMultiPartial g (a - i, b - j) x‖ ≤
        A * B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    have hi' : i ≤ a := by have := Finset.mem_range.mp hi; omega
    have hj' : j ≤ b := by have := Finset.mem_range.mp hj; omega
    have hsum : i + j + (a - i + (b - j)) = a + b := by omega
    have hdiff : a - i + (b - j) = a + b - (i + j) := by omega
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    calc
      _ ≤ (a.choose i : ℝ) * (b.choose j : ℝ) *
          (A * R ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2) *
          (B * R ^ (a - i + (b - j)) * (Nat.factorial (a - i + (b - j)) : ℝ) ^ 2) := by
        gcongr
        · exact hfjet i j
        · exact hgjet (a - i) (b - j)
      _ = (A * B * R ^ (a + b)) *
          ((a.choose i : ℝ) * (b.choose j : ℝ) * (Nat.factorial (i + j) : ℝ) ^ 2 *
            (Nat.factorial (a + b - (i + j)) : ℝ) ^ 2) := by
        have hpow : R ^ (i + j) * R ^ (a - i + (b - j)) = R ^ (a + b) := by
          rw [← pow_add, hsum]
        calc
          _ = (A * B * (R ^ (i + j) * R ^ (a - i + (b - j)))) *
              ((a.choose i : ℝ) * (b.choose j : ℝ) * (Nat.factorial (i + j) : ℝ) ^ 2 *
                (Nat.factorial (a - i + (b - j)) : ℝ) ^ 2) := by ring
          _ = _ := by rw [hpow, hdiff]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (infraredJet_factorialTerm_le a b i j hi' hj') (by positivity)
  calc
    _ ≤ ∑ i ∈ Finset.range (a + 1),
        ‖∑ j ∈ Finset.range (b + 1), (a.choose i : ℂ) * (b.choose j : ℂ) *
          shellMultiPartial f (i, j) x * shellMultiPartial g (a - i, b - j) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        A * B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => hterm i hi j hj))
    _ = ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) *
        (A * B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by simp; ring
    _ ≤ (2 : ℝ) ^ a * 2 ^ b *
        (A * B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
      have ha : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        exact_mod_cast infrared_succ_le_two_pow a
      have hb : ((b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
        exact_mod_cast infrared_succ_le_two_pow b
      gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

end TiltedIsing.Impl.RG
