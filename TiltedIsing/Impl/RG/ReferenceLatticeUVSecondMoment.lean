-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVWeightedPlanar
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTrace
import Mathlib.Tactic

/-! # Second moment of an ultraviolet shell -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set

private theorem planarSecondMoment_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => ‖x‖^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => t^2 * Real.exp (-a * Real.sqrt t))]
  have hi : IntegrableOn (fun t : ℝ => t^3 * Real.exp (-a * Real.sqrt t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (3 : ℕ))
        (by norm_num) (by norm_num) ha)
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine hi.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [hdim, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

/-- The planar shell has a second moment of order the inverse cube of its
momentum scale, uniformly in the chirality. -/
theorem referenceLatticePlanarShell_secondMoment_bound (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, ∀ ω : Bool,
      Integrable (fun x => ‖x‖^2 * ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖) ∧
      (∫ x, ‖x‖^2 * ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖) ≤ C * (2 : ℝ)^(-3*h) := by
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let G := fun x : ℝ × ℝ => ‖x‖^2 * Real.exp (-a * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := planarSecondMoment_integrable a ha
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨C₀ * (I + 1), by positivity, ?_⟩
  intro h ω
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  let P := fun x : ℝ × ℝ => ‖x‖^2 * ‖F x‖
  have hcont : Continuous F := TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
    (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
    (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)
  have hP : Continuous P := by unfold P; fun_prop
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s⁻¹ * G (s • x)) :=
    (hG.comp_smul hs.ne').const_mul _
  have hdom (x : ℝ × ℝ) : P x ≤ C₀ * s⁻¹ * G (s • x) := by
    have hnorm : s * ‖x‖ ≤ s * momentumNorm x :=
      mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le
    have hexp : Real.exp (-a * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-a * Real.sqrt (s * ‖x‖)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_le_sqrt hnorm]
    have hf : ‖F x‖ ≤ C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖)) :=
      (hdec h ω x).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    calc
      P x ≤ ‖x‖^2 * (C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖))) :=
        mul_le_mul_of_nonneg_left hf (sq_nonneg _)
      _ = C₀ * s⁻¹ * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        field_simp
        <;> ring
  have hPi : Integrable P := hM.mono' hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P x by dsimp [P]; positivity)] using hdom x)
  refine ⟨hPi, ?_⟩
  change (∫ x, P x) ≤ _
  calc
    _ ≤ ∫ x, C₀ * s⁻¹ * G (s • x) := integral_mono hPi hM hdom
    _ = C₀ * I * s⁻¹ ^ 3 := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s⁻¹ * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ _ := by
      change C₀ * I * (((2 : ℝ)^h)⁻¹)^3 ≤ C₀ * (I + 1) * (2 : ℝ)^(-3*h)
      rw [show -3*h = -(h*3) by ring, zpow_neg, zpow_mul, inv_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- A planar shell pair has a scale-dependent second moment. -/
theorem referenceLatticePlanarShellPair_secondMoment_bound (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ h j : ℤ, ∀ ω ν : Bool,
      Integrable (fun x => ‖x‖^2 *
        (‖shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω) x‖ *
         ‖shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ j ν) x‖)) ∧
      (∫ x, ‖x‖^2 *
        (‖shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω) x‖ *
         ‖shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ j ν) x‖)) ≤
        C * (2 : ℝ)^j * (2 : ℝ)^(-3*h) := by
  obtain ⟨C₁, hC₁, hmoment⟩ := referenceLatticePlanarShell_secondMoment_bound χ
  obtain ⟨C₂, a, hC₂, ha, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro h j ω ν
  let F (k : ℤ) (σ : Bool) := shellInverseFourierInterpolation
    (referenceLatticeShellProfilePropagator χ k σ)
  let P := fun x : ℝ × ℝ => ‖x‖^2 * (‖F h ω x‖ * ‖F j ν x‖)
  let Q := fun x : ℝ × ℝ => (C₂ * (2 : ℝ)^j) * (‖x‖^2 * ‖F h ω x‖)
  have hcont (k : ℤ) (σ : Bool) : Continuous (F k σ) :=
    TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator_contDiff χ k σ).continuous
      (referenceLatticeShellProfilePropagator_hasCompactSupport χ k σ)
  have hP : Continuous P := by unfold P; fun_prop
  have hQ : Integrable Q := (hmoment h ω).1.const_mul _
  have hdom (x : ℝ × ℝ) : P x ≤ Q x := by
    have he : Real.exp (-a * Real.sqrt ((2 : ℝ)^j * momentumNorm x)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.sqrt_nonneg _)
    have hf : ‖F j ν x‖ ≤ C₂ * (2 : ℝ)^j := by
      calc
        _ ≤ C₂ * (2 : ℝ)^j * Real.exp (-a * Real.sqrt ((2 : ℝ)^j * momentumNorm x)) := hdec j ν x
        _ ≤ C₂ * (2 : ℝ)^j * 1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := mul_one _
    dsimp [P, Q]
    nlinarith [norm_nonneg (F h ω x), sq_nonneg ‖x‖,
      mul_nonneg (sq_nonneg ‖x‖) (norm_nonneg (F h ω x))]
  have hPi : Integrable P := hQ.mono' hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P x by dsimp [P]; positivity)] using hdom x)
  refine ⟨hPi, ?_⟩
  change (∫ x, P x) ≤ _
  calc
    _ ≤ ∫ x, Q x := integral_mono hPi hQ hdom
    _ = (C₂ * (2 : ℝ)^j) * (∫ x, ‖x‖^2 * ‖F h ω x‖) := integral_const_mul _ _
    _ ≤ (C₂ * (2 : ℝ)^j) * (C₁ * (2 : ℝ)^(-3*h)) :=
      mul_le_mul_of_nonneg_left (hmoment h ω).2 (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG
