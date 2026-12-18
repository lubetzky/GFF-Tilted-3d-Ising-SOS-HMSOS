-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! # Factorials of the ordinary orders of a mixed cumulant -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- After extracting (k) direction slots, the factorial in the row price
is bounded by the order-(p) binomial coefficient and a (k)-dependent
constant. The two prices apply to ordinary and fixed slots respectively. -/
theorem stagedSelectedOrder_scalar_le_of_pos (k p : ℕ) (hk : 0 < k) {A F : ℝ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) :
    let r := k + p - 1
    (‖((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹‖ / (r+1).factorial) *
      (((r-1).factorial : ℝ) / 4^(r+1) * A^r) * F^(r-p) ≤
        (k.factorial : ℝ) * (A * F)^(k-1) * ((p+k).choose k : ℝ) * A^p := by
  intro r
  have hr : r + 1 = k + p := by dsimp only [r]; omega
  have hp : r = p + (k-1) := by dsimp only [r]; omega
  have hk' : r-p = k-1 := by omega
  have hpFac : 0 < (p.factorial : ℝ) := by positivity
  have hFac : 0 < ((k+p).factorial : ℝ) := by positivity
  have hNorm :
      ‖((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹‖ / (r+1).factorial =
        (p.factorial : ℝ)⁻¹ := by
    rw [hr, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    field_simp
  have hCount : ((r-1).factorial : ℝ) ≤
      ((p+k).choose k : ℝ) * (k.factorial : ℝ) * (p.factorial : ℝ) := by
    have hChoose := Nat.add_choose_mul_factorial_mul_factorial p k
    have hNat : (r-1).factorial ≤ (p+k).choose k * k.factorial * p.factorial := by
      rw [Nat.mul_right_comm, hChoose]
      exact Nat.factorial_le (by omega)
    exact_mod_cast hNat
  have hLoss : ((r-1).factorial : ℝ) / 4^(r+1) ≤ (r-1).factorial := by
    apply div_le_self (by positivity)
    exact one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num)
  have hPrice : (p.factorial : ℝ)⁻¹ * ((r-1).factorial : ℝ) ≤
      ((p+k).choose k : ℝ) * (k.factorial : ℝ) := by
    rw [inv_mul_eq_div, div_le_iff₀ hpFac]
    exact hCount
  rw [hNorm, hk', show A^r = A^p * A^(k-1) by rw [hp, pow_add]]
  calc
    _ ≤ (p.factorial : ℝ)⁻¹ * (((r-1).factorial : ℝ) * (A^p * A^(k-1))) * F^(k-1) := by
      gcongr
    _ = ((p.factorial : ℝ)⁻¹ * ((r-1).factorial : ℝ)) * (A^p * A^(k-1)) * F^(k-1) := by ring
    _ ≤ (((p+k).choose k : ℝ) * (k.factorial : ℝ)) * (A^p * A^(k-1)) * F^(k-1) := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The connected factorial estimate for at least two direction slots. -/
theorem stagedSelectedOrder_scalar_le (k p : ℕ) (hk : 2 ≤ k) {A F : ℝ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) :
    let r := k + p - 1
    (‖((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹‖ / (r+1).factorial) *
      (((r-1).factorial : ℝ) / 4^(r+1) * A^r) * F^(r-p) ≤
        (k.factorial : ℝ) * (A * F)^(k-1) * ((p+k).choose k : ℝ) * A^p :=
  stagedSelectedOrder_scalar_le_of_pos k p (by omega) hA hF

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
