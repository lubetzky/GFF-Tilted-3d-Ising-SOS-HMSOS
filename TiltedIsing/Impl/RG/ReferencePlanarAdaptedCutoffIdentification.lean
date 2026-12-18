-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import Mathlib.Tactic

/-! # Adapted initial shell and unit-scale profile

The profile identity is only the numerator of the coordinate change. The
covariance denominator, Fourier Jacobian, potential and endpoint measures
still require transformation before the endpoint is identified.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The dressed initial shell numerator is the unit initial shell numerator
at the adapted, rescaled momentum. -/
theorem referencePlanar_initialShellCutoff_adapted
    (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (q : ℝ × ℝ) :
    adaptedInfraredShellCutoff D 0 q =
      referenceDensityShellProfileCutoff 0
        (D.A ((infraredScale D.shell 0)⁻¹ • q)) := by
  have hs : infraredScale D.shell 1 = infraredScale D.shell 0 / 2 := by
    simp [infraredScale]
  have hp : infraredScale D.shell 0 ≠ 0 := by
    simp [infraredScale, ne_of_gt D.shell.dStar.property]
  unfold adaptedInfraredShellCutoff adaptedInfraredCutoff referenceDensityShellProfileCutoff
  rw [hχ, hs]
  simp only [neg_zero, zpow_zero, one_smul, zero_sub, neg_neg, zpow_one]
  congr 2
  rw [map_smul, map_smul, ← mul_smul]
  congr 1
  simp [div_eq_mul_inv, mul_inv_rev]

end TiltedIsing.Impl.RG
