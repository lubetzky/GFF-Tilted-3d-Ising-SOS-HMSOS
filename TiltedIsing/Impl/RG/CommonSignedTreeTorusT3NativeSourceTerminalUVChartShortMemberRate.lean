-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ENNReal

/-- The source charge cancels the support diameter and the inverse source
price in the short member budget. -/
theorem physicalT3_uvShortMember_charge_budget {F a δ scale s : ℝ}
    (hF : 0 < F) (ha : 0 < a) (hδ : 0 ≤ δ) (m : ℕ) :
    12 * ENNReal.ofReal δ * ENNReal.ofReal (scale / s^2) =
      ENNReal.ofReal ((a^(m+1)/F) * (F*(a⁻¹)^(m+1)*(12*δ*scale/s^2))) := by
  rw [← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hδ)]
  congr 1
  rw [inv_pow]
  field_simp [ha.ne', hF.ne']
  <;> ring

/-- Half of the available weighted line rate gives a volume-uniform
decay factor from the nonzero image distance at the shortest lift. -/
theorem physicalT3_uvShortMember_gain_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H s μ : ℝ}
    (hH : D.shapeConstant ≤ H) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hμ : 0 ≤ μ) :
    Real.exp (-(μ/2) * Real.sqrt (3 * vacuumTreeSystole T / 4)) ≤
      Real.exp (-(μ/2 * Real.sqrt (1/(8*H))) * Real.sqrt ((T.scale : ℝ)*s)) := by
  have hH₀ := D.shapeConstant_pos.trans_le hH
  have hWinding := vacuumTreeSystole_quarter_ge D hT hH
  have hScale : (T.scale : ℝ)*s*(1/(8*H)) ≤ 3*vacuumTreeSystole T/4 := by
    calc
      _ ≤ (T.scale : ℝ)/(8*H) := by
        rw [show (T.scale : ℝ)*s*(1/(8*H)) = (T.scale : ℝ)/(8*H)*s by ring]
        exact mul_le_of_le_one_right (by positivity) hs₁
      _ = 3*((T.scale : ℝ)/(24*H)) := by ring
      _ ≤ _ := by linarith only [hWinding]
  apply Real.exp_le_exp.mpr
  have hSqrt := Real.sqrt_le_sqrt hScale
  rw [Real.sqrt_mul (by positivity : 0 ≤ (T.scale : ℝ)*s)] at hSqrt
  nlinarith only [mul_le_mul_of_nonneg_left hSqrt hμ]

end TiltedIsing.Impl.RG.Packet3
