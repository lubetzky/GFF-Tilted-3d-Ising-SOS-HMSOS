-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Summation of the nonlinear finite-size shell bounds -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The marked and unmarked arity budgets sum on the same small
incoming joint mass. The linear factor in the number of tree edges
is absorbed by the arity factorial. -/
theorem referencePlanar_p115_branchingSeries_le_of_arityBounds
    (η M P Δ K e : ℝ≥0∞) (Z : ℕ → ℝ≥0∞) (hM : η*M ≤ 1) (hP : η*P ≤ 1)
    (hZ : ∀ k : ℕ,
      (((k+2).factorial : ℕ) : ℝ≥0∞) * Z k ≤
        (((k.factorial : ℕ) : ℝ≥0∞) / (4 : ℝ≥0∞)^(k+2) * η^(k+1)) *
        (((k+2 : ℕ) : ℝ≥0∞) * (Δ * M^(k+1)) +
          (2 * ((k+1 : ℕ) : ℝ≥0∞) + K) * e * P^(k+2))) :
    (∑' k, Z k) ≤ (η*M)*Δ + (2+K)*e*P*(η*P) := by
  let C := (η*M)*Δ + (2+K)*e*P*(η*P)
  have hk (k : ℕ) : Z k ≤ C * (1/2 : ℝ≥0∞)^(k+2) := by
    let b : ℝ≥0∞ := ((k+2 : ℕ) : ℝ≥0∞)
    let f : ℝ≥0∞ := ↑(k+2).factorial
    have hf : f ≠ 0 := by simp [f, Nat.factorial_ne_zero]
    have hft : f ≠ ⊤ := ENNReal.natCast_ne_top _
    have hfac : (k.factorial : ℝ≥0∞) * b ≤ f := by
      dsimp only [b, f]
      exact_mod_cast calc
        k.factorial * (k+2) ≤ (k+1).factorial * (k+2) :=
          Nat.mul_le_mul_right _ (Nat.factorial_le (Nat.le_succ _))
        _ = (k+2).factorial := by rw [mul_comm ((k+1).factorial), ← Nat.factorial_succ (k+1)]
    have hb : 1 ≤ b := by dsimp [b]; norm_cast; omega
    have hedge : 2 * ((k+1 : ℕ) : ℝ≥0∞) + K ≤ b * (2+K) := by
      rw [mul_add, mul_comm b 2]
      exact add_le_add (mul_le_mul' le_rfl (by dsimp [b]; norm_cast; omega))
        (le_mul_of_one_le_left' hb)
    have hMpow : (η*M)^(k+1) ≤ η*M := by
      simpa only [pow_one] using pow_le_pow_right_of_le_one' hM (show 1 ≤ k+1 by omega)
    have hPpow : (η*P)^(k+1) ≤ η*P := by
      simpa only [pow_one] using pow_le_pow_right_of_le_one' hP (show 1 ≤ k+1 by omega)
    have hp : (4 : ℝ≥0∞)⁻¹ ^ (k+2) ≤ (1/2 : ℝ≥0∞)^(k+2) :=
      pow_le_pow_left' (by
        rw [one_div, ENNReal.inv_le_inv]
        norm_num) _
    have hbound : f * Z k ≤ f * (C * (1/2 : ℝ≥0∞)^(k+2)) := by
      calc
        _ ≤ _ := hZ k
        _ ≤ ((k.factorial : ℝ≥0∞) / (4 : ℝ≥0∞)^(k+2) * η^(k+1)) *
              (b * (Δ * M^(k+1)) + b * (2+K) * e * P^(k+2)) :=
          mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' (mul_le_mul' hedge le_rfl) le_rfl))
        _ = ((k.factorial : ℝ≥0∞) * b) * ((4 : ℝ≥0∞)⁻¹ ^ (k+2)) *
              ((η*M)^(k+1)*Δ + (2+K)*e*P*(η*P)^(k+1)) := by
          rw [div_eq_mul_inv, ENNReal.inv_pow, pow_succ P (k+1)]
          simp only [mul_pow, mul_add, add_mul]
          ac_rfl
        _ ≤ _ := by
          have hC : (η*M)^(k+1)*Δ + (2+K)*e*P*(η*P)^(k+1) ≤ C :=
            add_le_add (mul_le_mul' hMpow le_rfl) (mul_le_mul' le_rfl hPpow)
          exact (mul_le_mul' (mul_le_mul' hfac hp) hC).trans_eq (by ac_rfl)
    have cancel (x : ℝ≥0∞) : f⁻¹ * (f * x) = x := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hf hft, one_mul]
    simpa only [cancel] using mul_le_mul' (show f⁻¹ ≤ f⁻¹ from le_rfl) hbound
  calc
    _ ≤ ∑' k : ℕ, C * (1/2 : ℝ≥0∞)^(k+2) := ENNReal.tsum_le_tsum hk
    _ ≤ C := by
      simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      norm_num
      have half : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact mul_le_of_le_one_right' (by rw [half]; exact ENNReal.inv_le_one.mpr (by norm_num))

end TiltedIsing.Impl.RG
