-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLineValues
public import TiltedIsing.Impl.RG.ReferencePlanarWidthPeriodization
import Mathlib.Tactic

/-! # Width-dependent potential line bound

The unit-width line majorant transports to a fixed positive Gaussian width.
The side restrictions ensure that the rescaled torus has side at least one.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A unit-width central-square majorant controls the fixed-width periodic
potential after scaling its argument and multiplying by the Gaussian prefactor. -/
theorem referencePlanar_widthPotentialLine_le (w L : ℝ) (hw : 0 < w)
    (hL : w ≤ L) (d : ℝ × ℝ) (hd : ‖d‖ ≤ L / 2)
    (g : ℝ × ℝ → ℝ≥0∞)
    (hg : ∀ x, ‖x‖ ≤ (L / w) / 2 →
      ‖referenceUV_gaussianTorusPotential (L / w)
        (referenceUV_toSquareTorus (L / w) x)‖ₑ ≤ g x) :
    ‖referencePlanar_widthPeriodicLift w L d‖ₑ ≤
      ENNReal.ofReal ((w ^ 2)⁻¹) * g (w⁻¹ • d) := by
  have hscaled : ‖w⁻¹ • d‖ ≤ (L / w) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
    have := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hw.le)
    convert this using 1 <;> field_simp <;> ring
  rw [referencePlanar_widthPeriodicLift, enorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg w))]
  exact mul_le_mul' le_rfl (hg _ hscaled)

end TiltedIsing.Impl.RG
