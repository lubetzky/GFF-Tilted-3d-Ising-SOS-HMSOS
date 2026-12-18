-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierUniqueness
public import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # Uniqueness from complex Fourier pairings

The same complex pairing is used by the finite-carrier exterior
readout and by Fourier uniqueness after removing the twist.
-/

public section

open MeasureTheory UnitAddTorus Filter

namespace TiltedIsing.Impl.RG

/-- Equality of the complex Fourier pairings determines the measure.
The modes with signs (p) and (-p) determine both real tests. -/
theorem referenceUV_torusKernel_ext_of_complexFourierTests
    {I : Type*} [Fintype I] {μ ν : VectorMeasure (UnitAddTorus I) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ p : I → ℤ,
      (∫ᵛ x, mFourier p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        (∫ᵛ x, mFourier p x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) :
    μ = ν := by
  apply referenceUV_torusKernel_ext_of_fourierTests
  intro p
  let X := UnitAddTorus I
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F : X → ℂ := mFourier p
  let G : X → ℂ := mFourier (-p)
  let R : X → ℝ := fun x => (F x).re
  let J : X → ℝ := fun x => (F x).im
  have hf (m : VectorMeasure X ℂ) [IsFiniteMeasure m.variation] : m.Integrable F :=
    Integrable.of_bound (mFourier p).continuous.measurable.aestronglyMeasurable ‖mFourier p‖
      (Eventually.of_forall (mFourier p).norm_coe_le_norm)
  have hg (m : VectorMeasure X ℂ) [IsFiniteMeasure m.variation] : m.Integrable G :=
    Integrable.of_bound (mFourier (-p)).continuous.measurable.aestronglyMeasurable ‖mFourier (-p)‖
      (Eventually.of_forall (mFourier (-p)).norm_coe_le_norm)
  have hr (m : VectorMeasure X ℂ) [IsFiniteMeasure m.variation] : m.Integrable R :=
    Complex.reCLM.integrable_comp (hf m)
  have hj (m : VectorMeasure X ℂ) [IsFiniteMeasure m.variation] : m.Integrable J :=
    Complex.imCLM.integrable_comp (hf m)
  have hsum : (fun x => F x + G x) = fun x => (2 : ℂ) * (R x : ℂ) := by
    funext x
    change mFourier p x + mFourier (-p) x = _
    rw [mFourier_neg]
    apply Complex.ext <;> simp [R, F, Complex.mul_re, Complex.mul_im] <;> ring
  have hsub : (fun x => F x - G x) = fun x => (2 * Complex.I) * (J x : ℂ) := by
    funext x
    change mFourier p x - mFourier (-p) x = _
    rw [mFourier_neg]
    apply Complex.ext <;> simp [J, F, Complex.mul_re, Complex.mul_im] <;> ring
  have hreal (m : VectorMeasure X ℂ) [IsFiniteMeasure m.variation] :
      (∫ᵛ x, F x ∂[B; m]) + (∫ᵛ x, G x ∂[B; m]) =
        (2 : ℂ) * (∫ᵛ x, R x ∂•m) := by
    have hi : m.Integrable (fun x => (R x : ℂ)) := Complex.ofRealCLM.integrable_comp (hr m)
    rw [← VectorMeasure.integral_fun_add (hf m) (hg m), hsum]
    exact (referenceUV_pair_const_mul m (fun x => (R x : ℂ)) hi 2).trans
      (congrArg (2 * ·) (referenceUV_pair_ofReal m R (hr m)))
  have himag (m : VectorMeasure X ℂ) [IsFiniteMeasure m.variation] :
      (∫ᵛ x, F x ∂[B; m]) - (∫ᵛ x, G x ∂[B; m]) =
        (2 * Complex.I) * (∫ᵛ x, J x ∂•m) := by
    have hi : m.Integrable (fun x => (J x : ℂ)) := Complex.ofRealCLM.integrable_comp (hj m)
    rw [← VectorMeasure.integral_fun_sub (hf m) (hg m), hsub]
    exact (referenceUV_pair_const_mul m (fun x => (J x : ℂ)) hi (2*Complex.I)).trans
      (congrArg ((2*Complex.I) * ·) (referenceUV_pair_ofReal m J (hj m)))
  exact ⟨mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      ((hreal μ).symm.trans ((congrArg₂ (· + ·) (h p) (h (-p))).trans (hreal ν))),
    mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      ((himag μ).symm.trans ((congrArg₂ (· - ·) (h p) (h (-p))).trans (himag ν)))⟩

end TiltedIsing.Impl.RG
