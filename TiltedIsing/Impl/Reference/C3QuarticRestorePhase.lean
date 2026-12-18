-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Balanced antiperiodic phases in the pinned quartic readout -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The four Fourier factors of a retained quartic word at a common
momentum, with the sign of each field in the exponent. -/
noncomputable def packet7C3QuarticFourierPhase (T : ℝ) (n : ℤ × ℤ)
    (ε : Fin 4 → Bool) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  ∏ i : Fin 4, Complex.exp (referenceDensityTorusRawFourierPhase T n
    (if ε i then x (.inl i) else -x (.inl i)))

private theorem quarticRawPhase_add (T : ℝ) (n : ℤ × ℤ) (x y : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase T n (x+y) =
      referenceDensityTorusRawFourierPhase T n x + referenceDensityTorusRawFourierPhase T n y := by
  simp only [referenceDensityTorusRawFourierPhase, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem quarticRawPhase_neg (T : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase T n (-x) = -referenceDensityTorusRawFourierPhase T n x := by
  simp only [referenceDensityTorusRawFourierPhase, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- A balanced four-field Fourier test cancels the antiperiodic
restoration signs. The pinned coefficient then pairs with the same test
and acquires exactly one factor of the torus area. -/
theorem packet7C3QuarticFourierPhase_restored_eq_area_mul_pinned
    (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (n : ℤ × ℤ)
    (ε : Fin 4 → Bool) (hε : (∑ i, if ε i then (1 : ℂ) else -1) = 0)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let F := packet7C3QuarticFourierPhase T n ε
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) =
      (T : ℂ)^2 * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  intro F
  let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
  let signed (i : Fin 4) (x : ℝ × ℝ) := if ε i then x else -x
  let phaseSign (i : Fin 4) := if ε i then (1 : ℂ) else -1
  let phase := referenceDensityTorusRawFourierPhase T n
  have hsigned (i : Fin 4) (x y : ℝ × ℝ) : signed i (x+y) = signed i x + signed i y := by
    by_cases h : ε i <;> simp [signed,h,add_comm]
  have hphase (i : Fin 4) (x : ℝ × ℝ) :
      referenceDensityTorusRawFourierPhase T n (signed i x) = phaseSign i * phase x := by
    by_cases h : ε i <;> simp [signed,phaseSign,h,phase,quarticRawPhase_neg]
  have hexp : Continuous fun x => Complex.exp (phase x) := by
    unfold phase referenceDensityTorusRawFourierPhase
    fun_prop
  have hm : Measurable F := by
    unfold F packet7C3QuarticFourierPhase
    apply Finset.measurable_prod
    intro i _
    have heval : Measurable (fun x : X => x (.inl i)) := measurable_pi_apply _
    exact hexp.measurable.comp (by
      change Measurable (fun x : X => if ε i = true then x (.inl i) else -x (.inl i))
      by_cases h : ε i = true
      · simpa only [ite_eq_left h] using heval
      · have hneg : Measurable (fun x : X => -x (.inl i)) := heval.neg
        simpa only [ite_eq_right h] using hneg)
  have hnorm (x : X) : ‖F x‖ ≤ 1 := by
    unfold F packet7C3QuarticFourierPhase
    rw [norm_prod]
    simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one, le_refl]
  have hrestored (a : ReferenceUVSquareTorus T) (x : X) :
      F (referenceUV_restoreLift T (a,x)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (a,x)) =
        F x := by
    let A := referenceUV_restoreLiftImages T (a,x)
    let y := referenceUV_squareCellLift T a
    have hslot (i : Fin 4) :
        Complex.exp (phase (signed i (referenceUV_restoreLift T (a,x) (.inl i)))) =
          referenceDensityTorusImageSign (A (.inl i)) *
            (Complex.exp (phase (signed i (x (.inl i)))) * Complex.exp (phaseSign i * phase y)) := by
      have hwrap :
          signed i (referenceUV_imageDisplacement T (A (.inl i))) =
            referenceUV_imageDisplacement T (if ε i then A (.inl i) else -A (.inl i)) := by
        by_cases h : ε i <;> simp [signed,h,referenceUV_imageDisplacement,mul_neg]
      have hchar : referenceDensityTorusImageSign (if ε i then A (.inl i) else -A (.inl i)) =
          referenceDensityTorusImageSign (A (.inl i)) := by
        by_cases h : ε i <;> simp [h, referenceDensityTorusImageSign_neg]
      rw [referenceUV_restoreLift_apply_eq_add_image T (a,x) (.inl i)]
      change Complex.exp (phase (signed i (x (.inl i) + y + referenceUV_imageDisplacement T (A (.inl i))))) = _
      rw [hsigned, hwrap]
      change Complex.exp (referenceDensityTorusRawFourierPhase T n
        (signed i (x (.inl i) + y) + (T * (↑(if ε i then A (.inl i) else -A (.inl i)).1 : ℝ),
          T * (↑(if ε i then A (.inl i) else -A (.inl i)).2 : ℝ)))) = _
      rw [referenceTorus_rawPhase_add_image T hT, hchar, hsigned, quarticRawPhase_add,
        Complex.exp_add, hphase i y]
    have htranslate : (∏ i : Fin 4, Complex.exp (phaseSign i * phase y)) = 1 := by
      rw [← Complex.exp_sum, ← Finset.sum_mul, show (∑ i, phaseSign i) = 0 from hε, zero_mul, Complex.exp_zero]
    have hsign : referenceUV_liftSign A * referenceUV_liftSign A = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one A with h | h <;> simp [h]
    change (∏ i : Fin 4, Complex.exp (phase (signed i (referenceUV_restoreLift T (a,x) (.inl i))))) *
      referenceUV_liftSign A = F x
    simp only [hslot, Finset.prod_mul_distrib, htranslate, mul_one]
    change (referenceUV_liftSign A * F x) * referenceUV_liftSign A = F x
    rw [mul_right_comm, hsign, one_mul]
  have harea : (∫ _ : ReferenceUVSquareTorus T, (1 : ℂ)) = (T : ℂ)^2 := by
    change (∫ _ : AddCircle T × AddCircle T, (1 : ℂ)
      ∂(volume : Measure (AddCircle T)).prod volume) = _
    calc
      _ = (∫ _ : AddCircle T, (1 : ℂ)) * (∫ _ : AddCircle T, (1 : ℂ)) := by
        simpa using integral_prod_mul (μ := (volume : Measure (AddCircle T))) (ν := volume)
          (fun _ : AddCircle T => (1 : ℂ)) (fun _ : AddCircle T => (1 : ℂ))
      _ = _ := by simp [measureReal_def, hT.le, pow_two]
  rw [referenceUV_restoreCoefficient_complexPair T μ F hm 1 hnorm]
  simp_rw [hrestored]
  have hconst (x : X) : (∫ _ : ReferenceUVSquareTorus T, F x) = T^2 • F x := by
    rw [← Complex.ofReal_pow, integral_const] at harea
    rw [integral_const]
    change ((volume : Measure (ReferenceUVSquareTorus T)).real Set.univ : ℂ) * 1 =
      ((T^2 : ℝ) : ℂ) at harea
    exact congrArg (fun t : ℝ => t • F x) (Complex.ofReal_injective (by simpa only [mul_one] using harea))
  simp_rw [hconst]
  rw [VectorMeasure.integral_fun_smul, Complex.real_smul, Complex.ofReal_pow]

end TiltedIsing.Impl.Reference
