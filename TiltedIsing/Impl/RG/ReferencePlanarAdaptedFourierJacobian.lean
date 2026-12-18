-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedShellMultiplier
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Fourier measure under the adapted unit-frame map -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The adapted unit-frame map has the usual linear change-of-variables
Jacobian. The determinant is kept in coordinate-free form. -/
theorem referencePlanar_adapted_fourierJacobian
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : s ≠ 0) :
    Measure.map (fun q : ℝ × ℝ => D.A (s⁻¹ • q)) volume =
      ENNReal.ofReal |(LinearMap.det
        (D.A.toLinearEquiv.toLinearMap.comp (s⁻¹ • LinearMap.id)))⁻¹| • volume := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    D.A.toLinearEquiv.toLinearMap.comp (s⁻¹ • LinearMap.id)
  have hL : LinearMap.det L ≠ 0 := by
    dsimp [L]
    rw [LinearMap.det_comp, LinearMap.det_smul]
    simp [hs, (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero]
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL

/-- In two dimensions the Jacobian of `q ↦ A q / s` is
`s² / |det A|` for the pushed-forward Fourier measure. -/
theorem referencePlanar_adapted_fourierJacobian_explicit
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) :
    Measure.map (fun q : ℝ × ℝ => D.A (s⁻¹ • q)) volume =
      ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume := by
  rw [referencePlanar_adapted_fourierJacobian D s hs.ne']
  congr 2
  rw [LinearMap.det_comp, LinearMap.det_smul]
  simp only [LinearMap.det_id, mul_one, Module.finrank_prod, Module.finrank_self,
    Nat.reduceAdd, inv_pow, mul_inv_rev, inv_inv, abs_mul, abs_inv, abs_pow, abs_of_pos hs]
  ring

end TiltedIsing.Impl.RG
