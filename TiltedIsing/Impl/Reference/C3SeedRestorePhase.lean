-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Restoration of neutral retained Fourier tests -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The sign in the argument of a retained antiperiodic character. -/
@[expose] def packet7C3RetainedPhaseSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The Fourier test for arbitrary retained modes in row order. -/
@[expose] noncomputable def packet7C3RetainedFourierPhase {f : ℕ} (T : ℝ)
    (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
    (packet7C3RetainedPhaseSign (ε i) • x (.inl i)))

/-- Zero total signed momentum cancels the translation part of restoration.
The antiperiodic factors cancel slot by slot, leaving one torus area. -/
theorem packet7C3RetainedFourierPhase_restored_eq_area_mul_pinned
    {f : ℕ} (T : ℝ) [Fact (0 < T)] (hT : 0 < T)
    (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool)
    (hzero : (∑ i, packet7C3RetainedPhaseSign (ε i) • referenceDensityShellMomentum T (n i)) = 0)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let F := packet7C3RetainedFourierPhase T n ε
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) =
      (T : ℂ)^2 * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  intro F
  let X := (Fin f ⊕ Fin 0) → ℝ × ℝ
  let e (i : Fin f) := packet7C3RetainedPhaseSign (ε i)
  let phase (i : Fin f) := referenceDensityTorusRawFourierPhase T (n i)
  have hm : Measurable F := by
    unfold F packet7C3RetainedFourierPhase
    apply Finset.measurable_prod
    intro i _
    have hc : Continuous (fun x : ℝ × ℝ => Complex.exp (phase i (e i • x))) := by
      unfold phase referenceDensityTorusRawFourierPhase
      fun_prop
    exact hc.measurable.comp (measurable_pi_apply _)
  have hnorm (x : X) : ‖F x‖ ≤ 1 := by
    unfold F packet7C3RetainedFourierPhase
    rw [norm_prod]
    simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one, le_refl]
  have htranslate (y : ℝ × ℝ) : (∏ i, Complex.exp (phase i (e i • y))) = 1 := by
    have h₁ := congrArg Prod.fst hzero
    have h₂ := congrArg Prod.snd hzero
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    rw [← Complex.exp_sum, ← Complex.exp_zero]
    congr 1
    simp only [phase, referenceDensityTorusRawFourierPhase, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_add_distrib]
    simp_rw [mul_left_comm _ (e _) _, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h₁, h₂]
    simp
  have hrestored (a : ReferenceUVSquareTorus T) (x : X) :
      F (referenceUV_restoreLift T (a,x)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (a,x)) =
        F x := by
    let A := referenceUV_restoreLiftImages T (a,x)
    let y := referenceUV_squareCellLift T a
    have hslot (i : Fin f) :
        Complex.exp (phase i (e i • referenceUV_restoreLift T (a,x) (.inl i))) =
          referenceDensityTorusImageSign (A (.inl i)) *
            (Complex.exp (phase i (e i • x (.inl i))) * Complex.exp (phase i (e i • y))) := by
      have hwrap : e i • referenceUV_imageDisplacement T (A (.inl i)) =
          referenceUV_imageDisplacement T (if ε i then A (.inl i) else -A (.inl i)) := by
        cases h : ε i <;> simp [e, h, packet7C3RetainedPhaseSign, referenceUV_imageDisplacement, mul_neg]
      have hchar : referenceDensityTorusImageSign (if ε i then A (.inl i) else -A (.inl i)) =
          referenceDensityTorusImageSign (A (.inl i)) := by
        cases h : ε i <;> simp [referenceDensityTorusImageSign_neg]
      rw [referenceUV_restoreLift_apply_eq_add_image T (a,x) (.inl i)]
      change Complex.exp (phase i (e i • (x (.inl i) + y + referenceUV_imageDisplacement T (A (.inl i))))) = _
      rw [smul_add, hwrap]
      change Complex.exp (referenceDensityTorusRawFourierPhase T (n i)
        (e i • (x (.inl i) + y) + (T * (↑(if ε i then A (.inl i) else -A (.inl i)).1 : ℝ),
          T * (↑(if ε i then A (.inl i) else -A (.inl i)).2 : ℝ)))) = _
      rw [referenceTorus_rawPhase_add_image T hT, hchar, smul_add, quarticRawPhase_add, Complex.exp_add]
    have hsign : referenceUV_liftSign A * referenceUV_liftSign A = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one A with h | h <;> simp [h]
    change (∏ i, Complex.exp (phase i (e i • referenceUV_restoreLift T (a,x) (.inl i)))) *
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
