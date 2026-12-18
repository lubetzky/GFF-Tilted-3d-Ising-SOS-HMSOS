-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Tactic

/-! # Local coordinates of lifted coefficient measures

GMT20 (6.37) and Appendix B. Once the torus coefficient is lifted to the
same relative coordinates as the planar coefficient, its local mass
and slope differ by the corresponding moments of the difference
measure. Total variation controls those moments, including measures
supported on collision diagonals.
-/

public section
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A real test of an anchored complex coefficient measure. The
zero-momentum value uses the constant test, and the two slope
coordinates use relative displacements up to the Fourier phase. -/
@[expose] noncomputable def referenceTorus_localMoment {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (f : X → ℝ) : ℂ :=
  μ.integral f (ContinuousLinearMap.lsmul ℝ ℝ)

/-- A weighted variation estimate for a lifted difference bounds the
difference of local readouts, including constant and displacement tests. -/
theorem referenceTorus_localMoment_sub_le_of_weightedVariation
    {X : Type*} [MeasurableSpace X] (μT μP : VectorMeasure X ℂ)
    (f w : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hT : μT.Integrable f) (hP : μP.Integrable f)
    (hf : ∀ x, ‖f x‖ ≤ w x)
    (hwt : ∫⁻ x, ENNReal.ofReal (w x) ∂(μT - μP).variation ≤ ENNReal.ofReal B) :
    ‖referenceTorus_localMoment μT f - referenceTorus_localMoment μP f‖ ≤ B := by
  have hest :
      ‖referenceTorus_localMoment (μT - μP) f‖ₑ ≤ ENNReal.ofReal B := by
    unfold referenceTorus_localMoment
    apply (VectorMeasure.enorm_integral_le_lintegral_enorm_transpose).trans
    simp only [VectorMeasure.variation_transpose_lsmul]
    calc
      (∫⁻ x, ‖f x‖ₑ ∂(μT - μP).variation) ≤
          ∫⁻ x, ENNReal.ofReal (w x) ∂(μT - μP).variation :=
        lintegral_mono (fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf x))
      _ ≤ _ := hwt
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hB] at hest
  unfold referenceTorus_localMoment at *
  rwa [VectorMeasure.integral_sub_vectorMeasure hT hP] at hest

end TiltedIsing.Impl.RG
