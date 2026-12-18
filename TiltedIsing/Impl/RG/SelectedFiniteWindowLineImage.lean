-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientChart
import Mathlib.Tactic

/-! # Image character of the finite-window UV line -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

/-- Every retained UV mode carries the same image character at the physical period,
including when the upper cutoff suppresses the mode. -/
theorem nativeLine_add_image (w : Window) (b : Bool) (x : ℝ × ℝ) (a : ℤ × ℤ) :
    nativeLine w b (x + referenceUV_imageDisplacement w.L a) =
      referenceDensityTorusImageSign a * nativeLine w b x := by
  have hphase (n : ℤ × ℤ) (y : ℝ × ℝ) :
      -Complex.I * (dot (adaptedMode w.L n) y : ℂ) =
        referenceDensityTorusRawFourierPhase w.L n y := rfl
  unfold nativeLine
  simp only [hphase, referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image w.L w.pos]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

/-- The UV line picks up one sign at each contracted endpoint. -/
theorem nativeLine_sub_add_images (w : Window) (b : Bool) (x y : ℝ × ℝ)
    (a d : ℤ × ℤ) :
    nativeLine w b (x + referenceUV_imageDisplacement w.L a -
      (y + referenceUV_imageDisplacement w.L d)) =
      referenceDensityTorusImageSign a * nativeLine w b (x-y) *
        referenceDensityTorusImageSign d := by
  have hd : x + referenceUV_imageDisplacement w.L a -
      (y + referenceUV_imageDisplacement w.L d) =
      (x-y) + referenceUV_imageDisplacement w.L (a-d) := by
    ext <;> simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring
  rw [hd, nativeLine_add_image, referenceUV_imageSign_sub]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
