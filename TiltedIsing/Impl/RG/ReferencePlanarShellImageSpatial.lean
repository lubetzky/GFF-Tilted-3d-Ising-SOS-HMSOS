-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Spatially decaying close-lift image error

On a close lift, part of the finite-size gain also pays for spatial decay.
This keeps a stretched exponential in the displacement for subsequent
integration of a marked shell line. -/

public section
namespace TiltedIsing.Impl.RG

/-- The close-lift shell error retains both a finite-size gain and a spatial
stretched exponential, uniformly in the upper cutoff. -/
theorem referencePlanar_finiteShell_sub_planar_spatial_bound
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
      (chirality : Bool) (x : ℝ × ℝ), h ≤ N → cstar ≤ L * (2 : ℝ) ^ h → ‖x‖ ≤ L / 4 →
      ‖referenceDensityFiniteTorusShellKernel L hL N h chirality x -
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality) (-x)‖ ≤
          C * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * L)) *
            Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * ‖x‖)) := by
  obtain ⟨C, a, hC, ha, hb⟩ := referenceTorus_finiteShell_sub_planar_bound cstar hcstar
  refine ⟨C, a / 2, hC, by positivity, ?_⟩
  intro L hL N h chirality x hh hs hx
  have hscale : 0 ≤ (2 : ℝ) ^ h := by positivity
  have hroot : Real.sqrt ((2 : ℝ) ^ h * ‖x‖) ≤
      Real.sqrt ((2 : ℝ) ^ h * L) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by linarith) hscale
  have hexp : Real.exp (-a * Real.sqrt ((2 : ℝ) ^ h * L)) ≤
      Real.exp (-(a / 2) * Real.sqrt ((2 : ℝ) ^ h * L)) *
        Real.exp (-(a / 2) * Real.sqrt ((2 : ℝ) ^ h * ‖x‖)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  exact (hb L hL N h chirality x hh hs hx).trans (by
    calc
      _ ≤ C * (2 : ℝ) ^ h *
          (Real.exp (-(a / 2) * Real.sqrt ((2 : ℝ) ^ h * L)) *
            Real.exp (-(a / 2) * Real.sqrt ((2 : ℝ) ^ h * ‖x‖))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring)

end TiltedIsing.Impl.RG
