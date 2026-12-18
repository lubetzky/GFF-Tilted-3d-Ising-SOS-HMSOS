-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
import Mathlib.Tactic

/-! # The joint arity reserve at the stopped restart price -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- An ordinary cap of one half leaves a positive allowance for the
planar input and UV winding price. The allowance is fixed from the scale
ceiling and a bound on the regular-shell forcing coefficient. -/
theorem sourcedStopped_jointReserve_of_priceCaps
    {L C sMax A : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hsMax : 0 ≤ sMax) (hA : 0 ≤ A) :
    ∃ ε > 0, ∀ {s bulkCap M Bw diameterWeight force : ℝ},
      0 ≤ s → s ≤ sMax → bulkCap ≤ 1 / 2 →
      M ≤ ε → Bw * diameterWeight ≤ ε → force ≤ A * M → 0 < diameterWeight →
      bulkCap + (L * s ^ 2) * (M + (max Bw (force / diameterWeight) * diameterWeight) * C) ≤ 1 := by
  let B := L * sMax ^ 2 * (1 + (A + 1) * C)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let ε := (2 * (B + 1))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro s bulkCap M Bw W force hs hsCap hBulk hM hW hF hWpos
  have hWε : ε ≤ (A + 1) * ε := by
    simpa only [add_mul, one_mul] using le_add_of_nonneg_left (mul_nonneg hA hε.le)
  have hPrice : max Bw (force / W) * W ≤ (A + 1) * ε := by
    rw [max_mul_of_nonneg _ _ hWpos.le, div_mul_cancel₀ _ hWpos.ne']
    exact max_le (hW.trans hWε) (hF.trans ((mul_le_mul_of_nonneg_left hM hA).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le)))
  have hArity : M + (max Bw (force / W) * W) * C ≤ ε + ((A + 1) * ε) * C :=
    add_le_add hM (mul_le_mul_of_nonneg_right hPrice hC)
  have hCharge : (L * s ^ 2) * (M + (max Bw (force / W) * W) * C) ≤ 1 / 2 := by
    calc
      _ ≤ (L * s ^ 2) * (ε + ((A + 1) * ε) * C) :=
        mul_le_mul_of_nonneg_left hArity (mul_nonneg hL (sq_nonneg _))
      _ ≤ (L * sMax ^ 2) * (ε + ((A + 1) * ε) * C) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsCap 2) hL) (by positivity)
      _ = B * ε := by dsimp only [B]; ring
      _ ≤ (B + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ = 1 / 2 := by dsimp only [ε]; field_simp [show B + 1 ≠ 0 by positivity]
  linarith only [hCharge, hBulk]

end TiltedIsing.Impl.RG.Packet3
