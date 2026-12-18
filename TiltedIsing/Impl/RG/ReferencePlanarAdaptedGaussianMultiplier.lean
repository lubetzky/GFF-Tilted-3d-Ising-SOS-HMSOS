-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCutoffIdentification
import Mathlib.Tactic

/-! # Gaussian multiplier in the adapted unit frame

This module identifies the GMT20 momentum norm with `|Aq| / √Δ` and the unit-frame
momentum norm with `|Aq| / s₀`. The lemma records the resulting multiplier
identity; it does not assert a change-of-variables theorem for the model.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The unit Gaussian multiplier in GMT20 coordinates equals that of a
Gaussian of width `s₀ / √Δ` in the adapted unit frame. -/
theorem referencePlanar_adaptedGaussian_multiplier
    (s₀ Δ a : ℝ) (hs : 0 < s₀) (hΔ : 0 < Δ) :
    Real.exp (-(a / Real.sqrt Δ)^2 / 4) =
      Real.exp (-((s₀ / Real.sqrt Δ)^2 * (a / s₀)^2) / 4) := by
  have hroot : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hΔ)
  have hs' : s₀ ≠ 0 := ne_of_gt hs
  congr 1
  field_simp

end TiltedIsing.Impl.RG
