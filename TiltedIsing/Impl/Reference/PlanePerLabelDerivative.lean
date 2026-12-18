-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneReadoutDerivative
public import TiltedIsing.Impl.Reference.PlaneFirstMomentMass
public import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Derivatives of the actual quadratic plane leaf readouts -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- The plane pairing is real linear in its momentum argument. -/
theorem planeLinePairing_smul_left (μ : ReferenceSamplingPlane) (t : ℝ)
    (y : ℝ × ℝ) :
    planeLinePairing P hs (t • μ) y = (t : ℂ) * planeLinePairing P hs μ y := by
  rw [planeLinePairing_apply, planeLinePairing_apply, inner_smul_left]
  rw [starRingEnd_apply, star_trivial]
  simp only [Complex.ofReal_mul]
  ring

/-- Scaling every slot momentum scales the quadratic leaf exponent by the same real parameter. -/
theorem planeLeafExponent_smul_left
    (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane) (t : ℝ)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    planeLeafExponent P hs (fun k => t • μ k) x =
      (t : ℂ) * planeLeafExponent P hs μ x := by
  unfold planeLeafExponent
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => planeLinePairing_smul_left P hs (μ k) t (x k)

/-- Along the conserved scalar momentum path, the two-field plane readout has derivative equal to
the integrated quadratic exponent. The second displacement moment is supplied by the plane mass
lemma `planeLabelMomentData_of_planeFamilyMass`. -/
theorem hasDerivAt_planeQuadraticLeafReadout_smul
    (D : AdaptedInfraredCutoffData)
    (α : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (hneutral : ∑ k, planeRetainedMomenta α u k = 0)
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hmom : ∀ i j : Fin 2 ⊕ Fin 0,
      Integrable (fun x => ‖x i - x j‖ ^ 2) U.variation)
    (a : ℝ) :
    HasDerivAt
      (fun t : ℝ => planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0)
        (v := 0) (packet7C3Parameters D) (planeHalf_pos D) U
        (fun k => t • planeRetainedMomenta α u k))
      (∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
          (planeRetainedMomenta α u) x *
        Complex.exp ((a : ℂ) * quadExponent (packet7C3Parameters D)
          (planeHalf_pos D) (planeRetainedMomenta α u) x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U]) a := by
  let μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane := planeRetainedMomenta α u
  let Φ : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℂ :=
    quadExponent (packet7C3Parameters D) (planeHalf_pos D) μ
  have hΦmeas : Measurable Φ := (continuous_quadExponent _ _ _).measurable
  have hΦre (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : (Φ x).re = 0 :=
    quadExponent_re _ _ _ _
  have hpair (b : Fin 2) :
      ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (μ (.inl 1))
        (planeUnit b)‖ ≤ planeSlotConst D * R := by
    have hsign : |jetLabelSign (α 1)| = 1 := by
      unfold jetLabelSign
      split <;> norm_num
    simpa [μ, planeRetainedMomenta] using
      norm_planeLinePairing_center_le D (u 1) (jetLabelSign (α 1)) hsign (hu 1) b
  have hC : 0 ≤ 2 * planeSlotConst D * R :=
    mul_nonneg (mul_nonneg (by norm_num) (planeSlotConst_nonneg D)) hR
  have hline (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ‖Φ x‖ ≤ (2 * planeSlotConst D * R) * ‖quadDisplacement x‖ := by
    change ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
      (μ (.inl 1)) (quadDisplacement x)‖ ≤
      (2 * planeSlotConst D * R) * ‖quadDisplacement x‖
    calc
      _ ≤ (‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
            (μ (.inl 1)) (planeUnit 0)‖ +
          ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
            (μ (.inl 1)) (planeUnit 1)‖) * ‖quadDisplacement x‖ :=
          norm_planeLinePairing_le _ _ _ _
      _ ≤ (planeSlotConst D * R + planeSlotConst D * R) *
          ‖quadDisplacement x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact add_le_add (hpair 0) (hpair 1)
      _ = _ := by ring
  have hΦsq : Integrable (fun x => ‖Φ x‖ ^ 2) U.variation := by
    have hdispsq : Integrable
        (fun x => ‖quadDisplacement x‖ ^ 2) U.variation := by
      simpa [quadDisplacement] using hmom (.inl 1) (.inl 0)
    refine (hdispsq.const_mul ((2 * planeSlotConst D * R) ^ 2)).mono'
      ((continuous_quadExponent _ _ _).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hline x)
    calc
      _ ≤ ((2 * planeSlotConst D * R) * ‖quadDisplacement x‖) ^ 2 := hsq
      _ = (2 * planeSlotConst D * R) ^ 2 * ‖quadDisplacement x‖ ^ 2 := by ring
  have hread (t : ℝ) :
      planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
        (packet7C3Parameters D) (planeHalf_pos D) U (fun k => t • μ k) =
      ∫ᵛ x, Complex.exp ((t : ℂ) * Φ x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    unfold planeLeafReadout
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [planeLeafPhase_eq_exp]
    rw [planeLeafExponent_smul_left (packet7C3Parameters D) (planeHalf_pos D) μ t x,
      planeLeafExponent_quad (packet7C3Parameters D) (planeHalf_pos D) μ hneutral x]
  have hgen := hasDerivAt_vectorIntegral_expLinear U Φ hΦmeas hΦre hΦsq a
  exact hgen.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hread t)

/-- At zero momentum the derivative is exactly the local first-moment contact term. -/
theorem hasDerivAt_planeQuadraticLeafReadout_smul_zero
    (D : AdaptedInfraredCutoffData)
    (α : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (hneutral : ∑ k, planeRetainedMomenta α u k = 0)
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hmom : ∀ i j : Fin 2 ⊕ Fin 0,
      Integrable (fun x => ‖x i - x j‖ ^ 2) U.variation) :
    HasDerivAt
      (fun t : ℝ => planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0)
        (v := 0) (packet7C3Parameters D) (planeHalf_pos D) U
        (fun k => t • planeRetainedMomenta α u k))
      (planeFirstMoment (packet7C3Parameters D) (planeHalf_pos D) U
        (planeRetainedMomenta α u)) 0 := by
  have h := hasDerivAt_planeQuadraticLeafReadout_smul D α u U hneutral R hR hu hmom 0
  apply h.congr_deriv
  simp [planeFirstMoment, quadExponent, quadDisplacement]

/-- Uniform in the scalar momentum, the derivative of a quadratic leaf is bounded by its first
displacement moment with the same selected-chart constant as `planeFirstMoment`. -/
theorem norm_planeQuadraticLeafReadout_smul_deriv_le
    (D : AdaptedInfraredCutoffData)
    (α : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hmom : ∀ i j : Fin 2 ⊕ Fin 0,
      Integrable (fun x => ‖x i - x j‖ ^ 2) U.variation)
    (a : ℝ) :
    ‖∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
        (planeRetainedMomenta α u) x *
      Complex.exp ((a : ℂ) * quadExponent (packet7C3Parameters D)
        (planeHalf_pos D) (planeRetainedMomenta α u) x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; U]‖ ≤
      (2 * planeSlotConst D * R) *
        ∫ x, ‖quadDisplacement x‖ ∂U.variation := by
  let μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane := planeRetainedMomenta α u
  let Φ : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℂ :=
    quadExponent (packet7C3Parameters D) (planeHalf_pos D) μ
  have hΦmeas : Measurable Φ := (continuous_quadExponent _ _ _).measurable
  have hΦre (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : (Φ x).re = 0 :=
    quadExponent_re _ _ _ _
  have hpair (b : Fin 2) :
      ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (μ (.inl 1))
        (planeUnit b)‖ ≤ planeSlotConst D * R := by
    have hsign : |jetLabelSign (α 1)| = 1 := by
      unfold jetLabelSign
      split <;> norm_num
    simpa [μ, planeRetainedMomenta] using
      norm_planeLinePairing_center_le D (u 1) (jetLabelSign (α 1)) hsign (hu 1) b
  have hC : 0 ≤ 2 * planeSlotConst D * R :=
    mul_nonneg (mul_nonneg (by norm_num) (planeSlotConst_nonneg D)) hR
  have hline (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ‖Φ x‖ ≤ (2 * planeSlotConst D * R) * ‖quadDisplacement x‖ := by
    change ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
      (μ (.inl 1)) (quadDisplacement x)‖ ≤
      (2 * planeSlotConst D * R) * ‖quadDisplacement x‖
    calc
      _ ≤ (‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
            (μ (.inl 1)) (planeUnit 0)‖ +
          ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
            (μ (.inl 1)) (planeUnit 1)‖) * ‖quadDisplacement x‖ :=
          norm_planeLinePairing_le _ _ _ _
      _ ≤ (planeSlotConst D * R + planeSlotConst D * R) *
          ‖quadDisplacement x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact add_le_add (hpair 0) (hpair 1)
      _ = _ := by ring
  have hΦsq : Integrable (fun x => ‖Φ x‖ ^ 2) U.variation := by
    have hdispsq : Integrable
        (fun x => ‖quadDisplacement x‖ ^ 2) U.variation := by
      simpa [quadDisplacement] using hmom (.inl 1) (.inl 0)
    refine (hdispsq.const_mul ((2 * planeSlotConst D * R) ^ 2)).mono'
      ((continuous_quadExponent _ _ _).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hline x)
    calc
      _ ≤ ((2 * planeSlotConst D * R) * ‖quadDisplacement x‖) ^ 2 := hsq
      _ = (2 * planeSlotConst D * R) ^ 2 * ‖quadDisplacement x‖ ^ 2 := by ring
  have hΦnorm : Integrable (fun x => ‖Φ x‖) U.variation := by
    refine (hΦsq.add (integrable_const (1 : ℝ))).mono' hΦmeas.aestronglyMeasurable.norm ?_
    filter_upwards with x
    change ‖‖Φ x‖‖ ≤ ‖Φ x‖ ^ 2 + 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (show ‖Φ x‖ ≤ ‖Φ x‖ ^ 2 + 1 by
        nlinarith [sq_nonneg (‖Φ x‖ - (1 / 2 : ℝ))])
  let G (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    Φ x * Complex.exp ((a : ℂ) * Φ x)
  have hGmeas : Measurable G := by
    dsimp [G]
    exact hΦmeas.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul hΦmeas))
  have hGnorm : Integrable (fun x => ‖G x‖) U.variation := by
    refine hΦnorm.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [G]
    have hmulre : (((a : ℂ) * Φ x).re) = 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hΦre x]
    rw [norm_mul, Complex.norm_exp, hmulre]
    simp
  have hGint : U.Integrable G := by
    refine ⟨hGmeas.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_norm_iff G).mp hGnorm.hasFiniteIntegral
  have hdispInt : Integrable (fun x => ‖quadDisplacement x‖) U.variation :=
    integrable_norm_of_sq
      (continuous_quadDisplacement.measurable.aestronglyMeasurable)
      (hmom (.inl 1) (.inl 0))
  have hmajor : Integrable
      (fun x => (2 * planeSlotConst D * R) * ‖quadDisplacement x‖) U.variation :=
    hdispInt.const_mul _
  have hpoint (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ‖G x‖ ≤ (2 * planeSlotConst D * R) * ‖quadDisplacement x‖ := by
    dsimp [G]
    have hmulre : (((a : ℂ) * Φ x).re) = 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hΦre x]
    rw [norm_mul, Complex.norm_exp, hmulre, Real.exp_zero, mul_one]
    exact hline x
  have hB : ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_mul_le ℝ ℂ
  calc
    _ ≤ ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ *
        ∫ x, ‖G x‖ ∂U.variation := VectorMeasure.norm_integral_le_integral_norm
    _ ≤ ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ *
        ∫ x, (2 * planeSlotConst D * R) * ‖quadDisplacement x‖ ∂U.variation := by
      exact mul_le_mul_of_nonneg_left
        (MeasureTheory.integral_mono_ae hGnorm hmajor
          (Filter.Eventually.of_forall hpoint)) (norm_nonneg _)
    _ ≤ 1 * ∫ x, (2 * planeSlotConst D * R) * ‖quadDisplacement x‖ ∂U.variation :=
      mul_le_mul_of_nonneg_right hB
        (integral_nonneg_of_ae
          (Filter.Eventually.of_forall fun x => mul_nonneg hC (norm_nonneg _)))
    _ = (2 * planeSlotConst D * R) *
        ∫ x, ‖quadDisplacement x‖ ∂U.variation := by
      rw [one_mul, integral_const_mul]

end TiltedIsing.Impl.Reference.Packet7R1
