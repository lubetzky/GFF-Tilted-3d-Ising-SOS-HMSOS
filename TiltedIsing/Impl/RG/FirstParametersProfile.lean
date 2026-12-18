-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredEvenRealCutoffNode

/-! # Inhabited cutoff profiles for the first parameter choice

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. The profile uses the product norm
in its plateau condition, exactly as the external-kernel estimates do.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- A fixed Gevrey-2 profile for the slow cutoff and its external extension.
The external extension uses this same profile at twice the slow radius.
The support and plateau use the product norm on `ℝ × ℝ`. -/
structure FirstParametersProfile where
  toFun : ℝ × ℝ → ℂ
  gevrey : IsGevreyTwo toFun
  support : Function.support toFun ⊆ Metric.closedBall (0 : ℝ × ℝ) 2
  plateau : ∀ q, ‖q‖ ≤ 1 → toFun q = 1

/-- Compiled profile instance: the radial transition has Euclidean inner
radius `√2` and outer radius `2`, hence the required product-norm plateau. -/
noncomputable def firstParametersProfile : FirstParametersProfile where
  toFun q := (infraredExternalCutoffProfile q : ℂ)
  gevrey := isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  support := infraredExternalCutoffProfile_support
  plateau q hq := by simp [infraredExternalCutoffProfile_one q hq]

/-- The actual slow cutoff is constructed from the same profile as the
external envelopes, with its own radius. Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
def FirstParametersUsesProfile (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) : Prop :=
  ∀ k, (D.chi k : ℂ) =
    firstIntegrationExternalCutoffSymbol D.weights ζ.toFun D.d.1 k

end TiltedIsing.Impl.RG
