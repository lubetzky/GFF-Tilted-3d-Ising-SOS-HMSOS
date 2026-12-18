-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteTorusPrescribedRG
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Inverse field normalization at a finite-volume stopping scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The normalization recursion with small shell ratios supplies a sublinear
inverse wave-function bound at the stopping scale. The scale inequality is
the lower stopping-scale bound from Corollary 5.35 [`cor:infrared-torus`]. This gives the
reserve needed for the curvature correction in the proof of Theorem 5.39 [`thm:canonical-local-limit`]. -/
theorem witnessLastMode_waveFunction_bound_of_ratio
    (H : FiniteTorusPrescribedHistory) (J : ℕ) (N s₀ cstar : ℝ)
    (hN : 1 ≤ N) (hcstar : 0 < cstar) (hstop : cstar ≤ N * (s₀ / (2 : ℝ) ^ J))
    (hratio : ∀ j < J, ‖H.z (j + 1)‖ ≤ 1 / 4) :
    ‖(H.Z J)⁻¹ - 1‖ ≤ (Real.sqrt (s₀ / cstar) + 1) * N ^ (1 / 2 : ℝ) := by
  have hbase : (4/3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hstep (j : ℕ) (hj : j < J) : ‖(1 + H.z (j + 1))⁻¹‖ ≤ Real.sqrt 2 := by
    have htriangle := norm_sub_le (1 + H.z (j + 1)) (H.z (j + 1))
    rw [add_sub_cancel_right, norm_one] at htriangle
    have hlow : (3/4 : ℝ) ≤ ‖1 + H.z (j + 1)‖ := by linarith [hratio j hj]
    rw [norm_inv]
    have hinv := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hlow) (by norm_num)).mpr hlow
    exact hinv.trans ((by norm_num : (3/4 : ℝ)⁻¹ = 4/3).le.trans hbase)
  have hi (j : ℕ) (hj : j ≤ J) : ‖(H.Z j)⁻¹‖ ≤ Real.sqrt ((2 : ℝ) ^ j) := by
    induction j with
    | zero => simp [H.Z_zero]
    | succ j ih =>
      rw [H.z_recursion, mul_inv, norm_mul, pow_succ, Real.sqrt_mul (by positivity)]
      exact mul_le_mul (ih (Nat.le_of_succ_le hj)) (hstep j (Nat.lt_of_succ_le hj))
        (norm_nonneg _) (Real.sqrt_nonneg _)
  have hpow : (2 : ℝ) ^ J ≤ (s₀ / cstar) * N := by
    have h := (le_div_iff₀ (show 0 < (2 : ℝ) ^ J by positivity)).mp
      (show cstar ≤ (N * s₀) / (2 : ℝ) ^ J by simpa only [mul_div_assoc] using hstop)
    calc
      _ ≤ (N * s₀) / cstar := (le_div_iff₀ hcstar).mpr (by rwa [mul_comm])
      _ = _ := by rw [mul_div_assoc, mul_comm]
  have hyn : 1 ≤ Real.sqrt N := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  calc
    _ ≤ ‖(H.Z J)⁻¹‖ + 1 := by simpa only [norm_one] using norm_sub_le (H.Z J)⁻¹ 1
    _ ≤ Real.sqrt ((s₀ / cstar) * N) + Real.sqrt N :=
      add_le_add ((hi J le_rfl).trans (Real.sqrt_le_sqrt hpow)) hyn
    _ = _ := by rw [Real.sqrt_mul' _ (by linarith : 0 ≤ N), ← add_one_mul, Real.sqrt_eq_rpow N]

end TiltedIsing.Impl.Transfer
