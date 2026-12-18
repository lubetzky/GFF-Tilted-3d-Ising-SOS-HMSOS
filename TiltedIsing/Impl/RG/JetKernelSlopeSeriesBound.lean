-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFourierDerivative
import Mathlib.Tactic

/-! # Weighted first-jet bound for a Fourier series
 The scalar estimate below includes both sources
of a first jet: differentiation of the phase at derivative order zero,
and differentiation of the explicit momentum at derivative order one.
Orders at least two contribute exactly zero.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The derivative of one Fourier/jet word is controlled by its actual
weighted coefficient sum. The moment constant is used only in the
zero-jet case; the higher-order words vanish before taking norms. -/
theorem jetFourierJet_first_bound {ι : Type*}
    (c : ι → ℂ) (v w : ι → ℝ) (s C : ℝ) (hs : 0 < s) (hC : 0 ≤ C)
    (hw : ∀ i, 1 ≤ w i) (hvbound : ∀ i, s * |v i| ≤ C * w i)
    (hc : Summable (fun i => ‖c i‖))
    (hv : Summable (fun i => ‖c i‖ * |v i|))
    (hweighted : Summable (fun i => ‖c i‖ * w i))
    (r : ℕ) (d : ℂ) (hd : ‖d‖ ≤ 1) :
    ‖((∑' i, c i * (Complex.I * (v i : ℂ))) * (0 : ℂ) ^ r +
        (∑' i, c i) * (r : ℂ) * (0 : ℂ) ^ (r - 1)) * d‖ ≤
      ((C + 1) / s) * (∑' i, ‖c i‖ * (s ^ r * w i)) := by
  let A := ∑' i, ‖c i‖ * w i
  have hA : 0 ≤ A := tsum_nonneg (fun i => mul_nonneg (norm_nonneg _) (le_trans zero_le_one (hw i)))
  have hmass : (∑' i, ‖c i‖ * (s ^ r * w i)) = s ^ r * A := by
    simp only [A, ← tsum_mul_left]
    apply tsum_congr
    intro i
    ring
  rw [hmass]
  have hmul (z : ℂ) : ‖z * d‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hd
  by_cases h0 : r = 0
  · subst r
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_one, one_mul,
      Nat.zero_sub] at *
    have hm : ‖∑' i, c i * (Complex.I * (v i : ℂ))‖ ≤ (C / s) * A := by
      have hn (i : ι) : ‖c i * (Complex.I * (v i : ℂ))‖ = ‖c i‖ * |v i| := by simp
      have hb (i : ι) : ‖c i‖ * |v i| ≤ (C / s) * (‖c i‖ * w i) := by
        have hi : |v i| ≤ C * w i / s :=
          (le_div_iff₀ hs).mpr (by simpa only [mul_comm s] using hvbound i)
        calc
          _ ≤ ‖c i‖ * (C * w i / s) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
          _ = _ := by ring
      calc
        _ ≤ ∑' i, ‖c i * (Complex.I * (v i : ℂ))‖ :=
          norm_tsum_le_tsum_norm (by simpa only [hn] using hv)
        _ = ∑' i, ‖c i‖ * |v i| := by simp only [hn]
        _ ≤ ∑' i, (C / s) * (‖c i‖ * w i) :=
          hv.tsum_le_tsum hb (hweighted.mul_left _)
        _ = _ := tsum_mul_left
    have hdiv : C / s ≤ (C + 1) / s := by gcongr; linarith
    exact (hmul _).trans (hm.trans (mul_le_mul_of_nonneg_right hdiv hA))
  by_cases h1 : r = 1
  · subst r
    simp only [pow_one, Nat.cast_one, mul_one, pow_zero, one_mul, zero_pow (by decide : 1 ≠ 0),
      mul_zero, zero_add, Nat.sub_self] at *
    have hm : ‖∑' i, c i‖ ≤ A :=
      (norm_tsum_le_tsum_norm hc).trans (hc.tsum_le_tsum
        (fun i => le_mul_of_one_le_right (norm_nonneg _) (hw i)) hweighted)
    have he : ((C + 1) / s) * (s * A) = (C + 1) * A := by field_simp
    rw [he]
    exact (hmul _).trans (hm.trans (by nlinarith))
  · have h2 : r - 1 ≠ 0 := by omega
    rw [zero_pow h0, zero_pow h2]
    simp only [mul_zero, zero_mul, add_zero, norm_zero]
    positivity

end TiltedIsing.Impl.RG
