-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPlanarMass
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow

import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTrace

import Mathlib.Tactic

/-! # Weighted planar ultraviolet shell mass -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set

private theorem referenceLattice_planarWeight_integrable (a : ℝ) (ha : 0 < a) :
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

/-- Positive ultraviolet scales have a common weighted planar shell mass. -/
theorem referenceLatticePlanarShell_weighted_mass_bound (χ : ReferenceLatticeProfile) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ h : ℤ, 0 ≤ h → ∀ ω : Bool,
      Integrable (fun x => ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖ *
        ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))) ∧
      (∫ x, ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖ *
        ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))) ≤ C * (2 : ℝ)^(-h) := by
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let G := fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-(a / 2) * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := referenceLattice_planarWeight_integrable (a / 2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a / 4, C₀ * (I + 1), by positivity, by positivity, ?_⟩
  intro h hh ω
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hh
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  let P := fun x : ℝ × ℝ => ‖F x‖ * ((1 + ‖x‖)^2 * Real.exp (2 * (a/4) * Real.sqrt ‖x‖))
  have hcont : Continuous F := TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
    (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
    (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)
  have hP : Continuous P := by unfold P; fun_prop
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s * G (s • x)) :=
    (hG.comp_smul hs.ne').const_mul _
  have hdom (x : ℝ × ℝ) : P x ≤ C₀ * s * G (s • x) := by
    have hgrow : ‖x‖ ≤ s * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs₁
    have hnorm : s * ‖x‖ ≤ s * momentumNorm x :=
      mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le
    have hexp : Real.exp (-a * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-a * Real.sqrt (s * ‖x‖)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_le_sqrt hnorm]
    have hroot := Real.sqrt_le_sqrt hgrow
    calc
      P x ≤ (C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖))) *
          ((1 + s * ‖x‖)^2 * Real.exp ((a / 2) * Real.sqrt (s * ‖x‖))) := by
        unfold P
        have hf : ‖F x‖ ≤ C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖)) :=
          (hdec h ω x).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        gcongr <;> nlinarith
      _ = C₀ * s * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -(a / 2) * Real.sqrt (s * ‖x‖) =
          -a * Real.sqrt (s * ‖x‖) + (a / 2) * Real.sqrt (s * ‖x‖) by ring, Real.exp_add]
        ring
  have hPi : Integrable P := hM.mono' hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P x by dsimp [P]; positivity)] using hdom x)
  refine ⟨hPi, ?_⟩
  change (∫ x, P x) ≤ _
  calc
    _ ≤ ∫ x, C₀ * s * G (s • x) := integral_mono hPi hM hdom
    _ = C₀ * I * s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ _ := by
      change C₀ * I * ((2 : ℝ)^h)⁻¹ ≤ C₀ * (I + 1) * (2 : ℝ)^(-h)
      rw [zpow_neg]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end TiltedIsing.Impl.RG
