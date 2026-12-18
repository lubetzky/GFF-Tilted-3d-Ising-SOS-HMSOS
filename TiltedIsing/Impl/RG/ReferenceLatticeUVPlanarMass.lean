-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellUnfolding
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTrace
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Planar shell mass -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set

private theorem planarWeight_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => (1 + t)^2 * Real.exp (-a * Real.sqrt t))]
  have hint (n : ℕ) : IntegrableOn
      (fun t : ℝ => t ^ n * Real.exp (-a * Real.sqrt t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n : ℝ))
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  have hsum := (hint 1).add (((hint 2).const_mul 2).add (hint 3))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, hdim, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

/-- Planar shell mass has the canonical inverse-scale bound. -/
theorem referenceLatticePlanarShell_mass_bound (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, ∀ ω : Bool,
      Integrable (fun x => ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖) ∧
      (∫ x, ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖) ≤ C * (2 : ℝ) ^ (-h) := by
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let G := fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := planarWeight_integrable a ha
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨C₀ * (I + 1), by positivity, ?_⟩
  intro h ω
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  have hcont : Continuous F := TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
    (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
    (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s * G (s • x)) :=
    (hG.comp_smul hs.ne').const_mul _
  have hdom (x : ℝ × ℝ) : ‖F x‖ ≤ C₀ * s * G (s • x) := by
    have hnorm : s * ‖x‖ ≤ s * momentumNorm x :=
      mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le
    have hexp : Real.exp (-a * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-a * Real.sqrt (s * ‖x‖)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_le_sqrt hnorm]
    have hw : 1 ≤ (1 + s * ‖x‖)^2 := by nlinarith [mul_nonneg hs.le (norm_nonneg x), sq_nonneg (s * ‖x‖)]
    calc
      _ ≤ C₀ * s * Real.exp (-a * Real.sqrt (s * momentumNorm x)) := hdec h ω x
      _ ≤ C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ C₀ * s * G (s • x) := by
        dsimp [G]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        have hh := mul_le_mul_of_nonneg_right hw
          (le_of_lt (Real.exp_pos (-a * Real.sqrt (s * ‖x‖))))
        exact mul_le_mul_of_nonneg_left (by simpa using hh) (by positivity)
  have hF : Integrable (fun x => ‖F x‖) :=
    hM.mono' hcont.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hdom x)
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ x, C₀ * s * G (s • x) := integral_mono hF hM hdom
    _ = C₀ * I * s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ _ := by
      change C₀ * I * ((2 : ℝ) ^ h)⁻¹ ≤ C₀ * (I + 1) * (2 : ℝ) ^ (-h)
      rw [zpow_neg]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Shell mass on every period quotient obeys a profile-only inverse-scale
bound, simultaneously for all invertible period matrices. -/
theorem referenceLatticeTorusShellMagnitude_mass_bound (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ, ∀ hB : B.det ≠ 0,
      ∀ h : ℤ, ∀ ω : Bool,
        (∫ x, referenceLatticeTorusShellMagnitude χ B h ω x
          ∂referenceLatticePeriodQuotientMeasure B hB) ≤ C * (2 : ℝ) ^ (-h) := by
  obtain ⟨C, hC, hmass⟩ := referenceLatticePlanarShell_mass_bound χ
  refine ⟨C, hC, ?_⟩
  intro B hB h ω
  obtain ⟨hplan, hp⟩ := hmass h ω
  rw [referenceLatticeTorusShellMagnitude_integral χ B hB h ω]
  have hc : IntegrableOn (referenceLatticeTorusShellImageKernel χ B h ω)
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)) := by
    apply ((referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).continuousOn.integrableOn_compact ?_).mono_set subset_closure
    exact (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure
  have hF : Integrable (shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator χ h ω)) := by
    apply (integrable_norm_iff ?_).mp hplan
    exact (TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
      (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)).aestronglyMeasurable
  have hb := referenceLatticeTorusShellImageKernel_lintegral_le_planar χ B hB h ω
  rw [← ofReal_integral_norm_eq_lintegral_enorm hc,
    ← ofReal_integral_norm_eq_lintegral_enorm hF] at hb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp hb
  exact hreal.trans hp

end TiltedIsing.Impl.RG
