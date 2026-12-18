-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
import Mathlib.Tactic

/-! # Spatial first-moment control from the pair weight -/

@[expose] public section

open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

open GMT20Parameters

/-- The exponential pair weight controls one spatial factor uniformly on the plane. -/
theorem packet8UVPairWeight_controls_spatialNorm
    (D : AdaptedInfraredCutoffData) {c : ℝ} (hc : 0 < c) (z : ℝ × ℝ) :
    ‖z‖ ≤ (packet8UVLengthUnit D)⁻¹ *
      ((1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
        Real.exp (c * Real.sqrt (packet8UVLengthUnit D * planeNorm z))) := by
  let s := packet8UVLengthUnit D
  let q := planeNorm z
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hq : 0 ≤ q := planeNorm_nonneg z
  have hn : ‖z‖ ≤ q := by
    rw [Prod.norm_def]
    exact max_le_iff.mpr ⟨by
      simpa [Real.norm_eq_abs, q] using abs_fst_le_planeNorm z, by
      simpa [Real.norm_eq_abs, q] using abs_snd_le_planeNorm z⟩
  have hx : 0 ≤ s * q := mul_nonneg hs.le hq
  have hpoly : s * q ≤ (1 + s * q) ^ 2 := by nlinarith [sq_nonneg (s * q)]
  have hexp : 1 ≤ Real.exp (c * Real.sqrt (s * q)) :=
    Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _))
  have hweight : s * ‖z‖ ≤
      (1 + s * q) ^ 2 * Real.exp (c * Real.sqrt (s * q)) := by
    calc
      s * ‖z‖ ≤ s * q := mul_le_mul_of_nonneg_left hn hs.le
      _ ≤ (1 + s * q) ^ 2 := hpoly
      _ ≤ (1 + s * q) ^ 2 * Real.exp (c * Real.sqrt (s * q)) :=
        le_mul_of_one_le_right (sq_nonneg _) hexp
  change ‖z‖ ≤ s⁻¹ * ((1 + s * q) ^ 2 *
    Real.exp (c * Real.sqrt (s * q)))
  calc
    ‖z‖ = s⁻¹ * (s * ‖z‖) := by field_simp [hs.ne']
    _ ≤ s⁻¹ * ((1 + s * q) ^ 2 * Real.exp (c * Real.sqrt (s * q))) :=
      mul_le_mul_of_nonneg_left hweight (inv_nonneg.mpr hs.le)

end TiltedIsing.Impl.RG.Weak51

end
