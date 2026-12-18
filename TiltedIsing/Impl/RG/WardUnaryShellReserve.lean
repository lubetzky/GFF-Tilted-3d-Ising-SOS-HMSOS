-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedShellAssembly
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The one-source reserve can be fixed before the period, shell and
marked input. Both the contraction and scalar prices fit at the same
field radius and activity threshold. -/
theorem wardUnaryShell_exists_reserve (Γ : ℝ) (hΓ : 1 ≤ Γ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ (99/100)*ρ ∧
      Γ ≤ (((99/100)*ρ)/4)^2 ∧
      16*Γ/((99/100)*ρ)^2 ≤ 1/100 ∧
      (16*(384/Real.pi^2))*(201/200)/ρ^2 ≤ 1/100 := by
  let C : ℝ := (16*(384/Real.pi^2))*(201/200)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let ρ := 100*(Γ+C+1)
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hρΓ : 100*Γ ≤ ρ := by dsimp only [ρ]; linarith
  have hρC : 100*C ≤ ρ := by dsimp only [ρ]; linarith
  have hρ₁ : 100 ≤ ρ := by linarith
  have hSΓ : Real.sqrt Γ ≤ Γ := by
    have hSq := Real.sq_sqrt (show 0 ≤ Γ by linarith)
    nlinarith [Real.sqrt_nonneg Γ]
  have hS : Real.sqrt (1/2 : ℝ) ≤ 3/4 := by
    nlinarith [Real.sqrt_nonneg (1/2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hGram : Γ ≤ (((99/100)*ρ)/4)^2 := by
    calc
      Γ = (Real.sqrt Γ)^2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (((99/100)*ρ)/4)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith) 2
  refine ⟨ρ, hρ, ?_, hGram, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hS hρ.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hρ₁ hρ.le]
  · change C / ρ^2 ≤ 1/100
    rw [div_le_iff₀ (sq_pos_of_pos hρ)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ρ by linarith) hρ.le]

/-- The carry, two contraction prices and scalar emission fit the
one-source shell inequalities at the numerical reserves. -/
theorem wardUnaryShell_budget_le (a b c v : ℝ≥0∞)
    (hb : b ≤ ENNReal.ofReal (1/100) * a) (hc : c ≤ ENNReal.ofReal (1/100) * a)
    (hv : v ≤ ENNReal.ofReal (2/100) * a) :
    ENNReal.ofReal (2/3) * a + (b+c) ≤ ENNReal.ofReal q * a ∧
      v + ENNReal.ofReal q * a ≤ a := by
  have hq : q = Real.sqrt (1/2) := by
    unfold q
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv]
    norm_num
  have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)
  have hNonneg := Real.sqrt_nonneg (1/2 : ℝ)
  have hLower : (2/3 : ℝ)+(1/100+1/100) ≤ q := by rw [hq]; nlinarith
  have hUpper : (2/100 : ℝ)+q ≤ 1 := by rw [hq]; nlinarith
  constructor
  · calc
      _ ≤ ENNReal.ofReal (2/3) * a +
          (ENNReal.ofReal (1/100) * a + ENNReal.ofReal (1/100) * a) :=
        add_le_add_right (add_le_add hb hc) _
      _ = ENNReal.ofReal ((2/3)+(1/100+1/100)) * a := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hLower) le_rfl
  · calc
      _ ≤ ENNReal.ofReal (2/100) * a + ENNReal.ofReal q * a := add_le_add_left hv _
      _ = ENNReal.ofReal ((2/100)+q) * a := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (hq ▸ hNonneg)]
      _ ≤ ENNReal.ofReal 1 * a := mul_le_mul' (ENNReal.ofReal_le_ofReal hUpper) le_rfl
      _ = a := by rw [ENNReal.ofReal_one, one_mul]

end TiltedIsing.Impl.RG.Weak51.WardMerger
