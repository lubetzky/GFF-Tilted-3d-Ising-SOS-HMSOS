-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopHigherScalarStep
import all TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import Mathlib.Tactic

/-! # Summing the higher scalar shell estimates on a transported band -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Every source order at least three pays at least one inverse power
of the shell scale after the source fugacity is removed. -/
theorem nativeUVC3ScalarScale_le {q k : ℕ} (hq : 3 ≤ q) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (b⁻¹^q * (2 : ℝ)^((2-(q : ℤ))*(k : ℤ))) ≤
      ENNReal.ofReal (b⁻¹^q)*(1/2 : ℝ≥0∞)^k := by
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' le_rfl
  have hpow : (1/2 : ℝ≥0∞)^k = ENNReal.ofReal ((2 : ℝ)^(-(k : ℤ))) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hpow]
  exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num)
    (by have := mul_le_mul_of_nonneg_right (by omega : (2-(q : ℤ)) ≤ -1)
          (by positivity : (0 : ℤ) ≤ k)
        simpa using this))

/-- Downward summation for a sequence of signed scalar measures. The
one-half scale gain pays for either absolute summation or signed
cutoff attenuation with rate three quarters. -/
theorem nativeUVC3ScalarSeries_le_of_geometricIncrements
    {q : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ) (γ : ℝ≥0∞)
    (W : ℕ → ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ)
    (lo hi : ℕ) (hlo : lo ≤ hi) (K D θ : ℝ≥0∞) (hθ : 3/4 ≤ θ) :
    let mass := referenceUV_uvScalarSeries (q := q) L κ γ
    mass (W hi) ≤ K*(1/2 : ℝ≥0∞)^hi →
    (∀ k, lo < k → k ≤ hi →
      mass (fun r χ α => W (k-1) r χ α - W k r χ α) ≤
        D*(1/2 : ℝ≥0∞)^k*θ^(hi-k)) →
    mass (W lo) ≤ (K+2*D)*(1/2 : ℝ≥0∞)^lo*θ^(hi-lo) := by
  intro mass hbase hstep
  refine Nat.decreasingInduction' (fun k hk hl ih => ?_) hlo ?_
  · have hnext := hstep (k+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hnext
    have ht : mass (W k) ≤
        mass (fun r χ α => W k r χ α - W (k+1) r χ α) + mass (W (k+1)) := by
      simpa only [sub_add_cancel] using scalar_series_add_le L κ γ
        (fun r χ α => W k r χ α - W (k+1) r χ α) (W (k+1))
    refine ht.trans ((add_le_add hnext ih).trans ?_)
    rw [show hi-k = hi-(k+1)+1 by omega, pow_succ θ, pow_succ (1/2 : ℝ≥0∞)]
    have hhalf : (1/2 : ℝ≥0∞) ≤ 3/4 := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hmul : (1/2 : ℝ≥0∞)*2 = 1 := by
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    have hthree : (1/2 : ℝ≥0∞) + 1 = (3/4 : ℝ≥0∞)*2 + 0 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div]
    have hlin : (D+(K+2*D))*(1/2 : ℝ≥0∞) =
        (1/2 : ℝ≥0∞)*K+((1/2 : ℝ≥0∞)+1)*D := by
      rw [add_mul, add_mul, mul_right_comm (2 : ℝ≥0∞) D, mul_comm (2 : ℝ≥0∞) (1/2 : ℝ≥0∞),
        hmul, one_mul]
      ring
    calc
      _ = ((D+(K+2*D))*(1/2 : ℝ≥0∞)) *
          ((1/2 : ℝ≥0∞)^k*θ^(hi-(k+1))) := by ring
      _ = ((1/2 : ℝ≥0∞)*K + ((1/2 : ℝ≥0∞)+1)*D) *
          ((1/2 : ℝ≥0∞)^k*θ^(hi-(k+1))) := by rw [hlin]
      _ ≤ (θ*K + (θ*2)*D)*((1/2 : ℝ≥0∞)^k*θ^(hi-(k+1))) := by
        rw [hthree, add_zero]
        exact mul_le_mul' (add_le_add (mul_le_mul' (hhalf.trans hθ) le_rfl)
          (mul_le_mul' (mul_le_mul' hθ le_rfl) le_rfl)) le_rfl
      _ = _ := by ring
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact hbase.trans (mul_le_mul' (le_add_right le_rfl) le_rfl)

end TiltedIsing.Impl.Reference
