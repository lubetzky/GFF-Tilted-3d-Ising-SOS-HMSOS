-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
import Mathlib.Tactic

/-! # A mixed calendar whose cut is at or before the birth -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- If the cut precedes or coincides with the birth, the marked recursion
uses only native ratios. The ordinary input remains the mixed track, so
the native-ratio path estimate uses the mixed ordinary mass budget. -/
theorem nativePositionPlaneMixedBirth_eq_nativeRatio_of_cut_le_birth
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (χ : Bool) (t h n : ℕ) (hh : h ≤ t)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a : ℂ) :
    nativePositionPlaneBirthTrackOn L D χ t U (fun k => if k < h then z k else nativeStepRatio D g k) a n =
      nativePositionPlaneBirthTrackOn L D χ t U (nativeStepRatio D g) a n := by
  apply nativePositionPlaneBirthTrackOn_congr_prefix
  · intro _ _; rfl
  · intro k _
    exact ite_eq_right (by omega)

end TiltedIsing.Impl.Reference.Packet7R1
