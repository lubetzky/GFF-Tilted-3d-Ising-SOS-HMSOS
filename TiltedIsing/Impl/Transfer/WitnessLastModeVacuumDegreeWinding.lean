-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Compare the complete-degree tail with a shell winding rate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The complete grid dimension is twice the number of period cells,
one Fourier character for each cell and each of the two flavours. -/
theorem witnessLastMode_vacuumGridDimension
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    d = 2 * Fintype.card ((ℤ × ℤ) ⧸ Γ) := by
  have h := Fintype.card_congr grid
  simpa only [FiniteVolumeBBFGrid, Fintype.card_prod, Fintype.card_fin, AddChar.card_eq] using h

/-- A strict field-radius reserve makes the omitted complete degrees
smaller than the shell winding rate when the grid grows at least
linearly with its side length and the shell scale is bounded above. -/
theorem witnessLastMode_vacuumDegreeTail_le_winding
    (t L s₀ : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hL : 0 < L) (hs₀ : 0 < s₀) :
    ∃ c > 0, ∀ (N s : ℝ) (d : ℕ), 1 ≤ N → 0 ≤ s → s ≤ s₀ → L * N ≤ d →
      t ^ (2 * d + 2) ≤ Real.exp (-c * Real.sqrt (N * s)) := by
  let c := (-Real.log t) * L / Real.sqrt s₀
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht ht₁)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro N s d hN hs hscale hd
  have hsqrt : Real.sqrt (N * s) ≤ N * Real.sqrt s₀ := by
    have hN₀ : 0 ≤ N := zero_le_one.trans hN
    rw [Real.sqrt_mul hN₀]
    have hNroot : Real.sqrt N ≤ N := by
      apply (Real.sqrt_le_left hN₀).mpr
      nlinarith
    exact mul_le_mul hNroot (Real.sqrt_le_sqrt hscale) (Real.sqrt_nonneg _) hN₀
  have hcmp : c * Real.sqrt (N * s) ≤ (-Real.log t) * ((2 * d + 2 : ℕ) : ℝ) := by
    calc
      _ ≤ c * (N * Real.sqrt s₀) :=
        mul_le_mul_of_nonneg_left hsqrt (by dsimp [c]; positivity)
      _ = (-Real.log t) * (L * N) := by
        dsimp only [c]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hs₀)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hlog.le
        push_cast
        linarith [(show (0 : ℝ) ≤ d from Nat.cast_nonneg d)]
  rw [← Real.exp_log ht, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  linarith

end TiltedIsing.Impl.Transfer
