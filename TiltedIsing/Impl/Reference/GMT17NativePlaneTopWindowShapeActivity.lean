-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShape
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # The bare shape activity at every incoming degree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- The two larger contour orientations and the single active
plaquette orientation, indexed uniformly at all positive even degrees. -/
def planeTopBareShapeOffset : (d : ℕ) → Bool → Fin (2 * (d + 1)) → Position
  | 0, _, _ => 0
  | 1, _, i => plaquetteOffset i
  | d + 2, b, i => contourOffset b (d + 3) i

/-- The degree-two bare interaction has zero activity. At valence
four, use one orientation with the sum of the two bare activities. -/
noncomputable def planeTopBareShapeActivity (v : ℝ) : ℕ → Bool → ℂ
  | 0, _ => 0
  | 1, b => if b then 0 else 2 * plaquetteActivity v
  | d + 2, b => (-1 : ℂ) ^ (d + 3) * plaquetteActivity v ^ (d + 2) * bondPrefactor b ^ (d + 3)

theorem planeTopBareShapeOffset_zero (d : ℕ) (b : Bool) :
    planeTopBareShapeOffset d b 0 = 0 := by
  rcases d with _ | _ | d
  · rfl
  · rfl
  · simp [planeTopBareShapeOffset, contourOffset]

theorem planeTopBareShapeOffset_injective_of_positive {d : ℕ} (hd : 0 < d) (b : Bool) :
    Function.Injective (planeTopBareShapeOffset d b) := by
  rcases d with _ | _ | d
  · omega
  · exact (by decide : Function.Injective plaquetteOffset)
  · exact contourOffset_injective b (d + 3)

/-- At every incoming degree the restored bare coefficient is the
finite sum of its actual shape coefficients and activities. -/
theorem planeBare_restored_eq_shapeSum {v : ℝ} (hv : v < 32) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) :
    planeBare (plaquetteParameter v) d w * (∏ j, fermiPhase (w j).2 (w j).1) =
      ∑ b : Bool, planeTopBareShapeActivity v d b *
        planeTopRestoredBareContour (planeTopBareShapeOffset d b) 0 w := by
  rcases d with _ | _ | d
  · simp [planeBare, planeTopBareShapeActivity]
  · simp [planeBare, bareCoordinate_plaquetteParameter hv, planeBareQuarticKernel,
      planeTopBareShapeActivity, planeTopBareShapeOffset, planeTopRestoredBareContour,
      mul_assoc]
  · simp only [planeBare, bareCoordinate_plaquetteParameter hv, planeBareHigherKernel,
      planeTopBareShapeActivity, planeTopBareShapeOffset, planeTopRestoredBareContour, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by
      rw [show d + 3 - 1 = d + 2 by omega, mul_assoc, Finset.sum_mul]

end TiltedIsing.Impl.Reference.GMT17Native
