-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Tactic

/-! # Degree costs of a complete correction placement -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators

/-- The retained fields, residual contractions, and the two Boolean
choices per complete slot all fit in a single degree weight. -/
theorem correctionDegreeCosts_le
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (c : Pos) {s g : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hg : 0 ≤ g) :
    c.val^n * (g*s)^(q-(r-1)) * (∏ i, (4 : ℝ)^(f.words i).length) ≤
      ∏ i, (4 * max 1 c.val * max 1 (Real.sqrt g))^(f.words i).length := by
  classical
  have hN : ∑ i, (f.words i).length = q+q+n := by
    simpa using jetKernelOneStep_sum_occurrences f (fun _ => (1 : ℕ))
  simp only [Finset.prod_pow_eq_pow_sum, hN]
  let C := max (1 : ℝ) c.val
  let G := max (1 : ℝ) (Real.sqrt g)
  have hC : 1 ≤ C := le_max_left _ _
  have hG : 1 ≤ G := le_max_left _ _
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hc₀ : 0 ≤ c.val := c.property.le
  have h₁ : c.val^n ≤ C^(q+q+n) :=
    (pow_le_pow_left₀ hc₀ (le_max_right _ _) n).trans
      (pow_le_pow_right₀ hC (by omega))
  have h₂ : (g*s)^(q-(r-1)) ≤ G^(q+q+n) := calc
    _ ≤ (G^2)^(q-(r-1)) := by
      apply pow_le_pow_left₀ (mul_nonneg hg hs)
      calc
        g*s ≤ g * 1 := mul_le_mul_of_nonneg_left hs₁ hg
        _ = (Real.sqrt g)^2 := by rw [mul_one, Real.sq_sqrt hg]
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    _ = G^(2*(q-(r-1))) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hG (by omega)
  change c.val^n * (g*s)^(q-(r-1)) * 4^(q+q+n) ≤ (4*C*G)^(q+q+n)
  conv_rhs => rw [mul_pow, mul_pow]
  calc
    _ ≤ C^(q+q+n) * G^(q+q+n) * 4^(q+q+n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ac_rfl

end TiltedIsing.Impl.RG.P188
