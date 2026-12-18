-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Paying the incoming field normalization in the degree weight -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The working width `24ρ/25` leaves a uniform reserve for the inverse
divisor at the small-disc guard. -/
theorem nativeColumn_workingWeight_mul_sqrt_divisor_le
    {ρ : ℝ} {d : ℂ} (hρ : 0 ≤ ρ) (hd : ‖d‖ ≤ 201/200) :
    ((24/25 : ℝ)*ρ) * Real.sqrt ‖d‖ ≤ ρ := by
  apply (sq_le_sq₀ (by positivity) hρ).mp
  rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc
    _ ≤ ((24/25 : ℝ)*ρ)^2 * (201/200) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg ρ]

/-- The same working width leaves the one-shell unary and connected
Gram reserves. -/
theorem nativeColumn_workingWeight_reserves
    {ρ Γ : ℝ} (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ) (h : 20 * Real.sqrt Γ ≤ ρ) :
    let A := (24/25 : ℝ)*ρ
    ρ * Real.sqrt (1/2) + A/4 ≤ A ∧
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A ∧ Γ ≤ (A/4)^2 := by
  intro A
  have hs : Real.sqrt (1/2 : ℝ) ≤ 18/25 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hmain := mul_le_mul_of_nonneg_left hs hρ
  have hres : Real.sqrt Γ ≤ A/4 := by dsimp only [A]; linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [A]; linarith
  · dsimp only [A]; linarith
  · simpa only [Real.sq_sqrt hΓ] using pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hres 2

end TiltedIsing.Impl.Reference.Packet7R1
