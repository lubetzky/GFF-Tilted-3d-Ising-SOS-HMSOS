-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVShellDecay
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Weighted spatial mass of a continuum UV shell

 (2.2), in the square lift. The maximum-norm radial integral
gives the same constants for every torus size and upper cutoff.
-/

public section
open MeasureTheory Set
namespace TiltedIsing.Impl.RG

/-- The planar stretched exponential is integrable with two spatial moments. -/
theorem referenceUV_planar_weight_integrable (a : ℝ) (ha : 0 < a) :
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

/-- Uniform weighted shell-row mass (2.2). The weight has a
two-moment reserve, and the scale factor comes from the two-dimensional
Jacobian and the one-dimensional degree of the propagator. -/
theorem referenceUV_finiteShell_weighted_mass (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool) (κ : ℝ),
        0 ≤ h → h ≤ N → cstar ≤ L * (2 : ℝ) ^ h → κ ≤ κ₀ →
        (∫ x : ℝ × ℝ in Metric.closedBall 0 (L / 2),
          ‖referenceDensityFiniteTorusShellKernel L hL N h chirality x‖ *
            ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))) ≤ C * (2 : ℝ) ^ (-h) := by
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := referenceUV_finiteShell_decay cstar hcstar
  let G := fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-(a / 2) * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := referenceUV_planar_weight_integrable (a / 2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a / 4, C₀ * (I + 1), by positivity, by positivity, ?_⟩
  intro L hL N h chirality κ hh₀ hh hstop hκ
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hh₀
  let P := fun x : ℝ × ℝ => ‖referenceDensityFiniteTorusShellKernel L hL N h chirality x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))
  let B := Metric.closedBall (0 : ℝ × ℝ) (L / 2)
  have hcont : Continuous P := by
    unfold P referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hP : IntegrableOn P B := hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s * G (s • x)) :=
    ((hG.comp_smul hs.ne').const_mul _)
  have hdom (x : ℝ × ℝ) (hx : x ∈ B) : P x ≤ C₀ * s * G (s • x) := by
    have hx' : ‖x‖ ≤ L / 2 := by simpa [B, dist_zero_right] using hx
    have hgrow : ‖x‖ ≤ s * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs₁
    have hroot := Real.sqrt_le_sqrt hgrow
    have hexp : 2 * κ * Real.sqrt ‖x‖ ≤ (a / 2) * Real.sqrt (s * ‖x‖) := by
      calc
        _ ≤ (a / 2) * Real.sqrt ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)
    calc
      P x ≤ (C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖))) *
          ((1 + s * ‖x‖)^2 * Real.exp ((a / 2) * Real.sqrt (s * ‖x‖))) := by
        unfold P
        gcongr
        · exact hdec L hL N h chirality x hh hstop hx'
      _ = C₀ * s * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -((a / 2)) * Real.sqrt (s * ‖x‖) =
          -a * Real.sqrt (s * ‖x‖) + (a / 2) * Real.sqrt (s * ‖x‖) by ring, Real.exp_add]
        ring
  change (∫ x in B, P x) ≤ _
  calc
    _ ≤ ∫ x in B, C₀ * s * G (s • x) :=
      setIntegral_mono_on hP hM.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, C₀ * s * G (s • x) :=
      setIntegral_le_integral hM (Filter.Eventually.of_forall fun _ => by dsimp [G]; positivity)
    _ = C₀ * I * s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TiltedIsing.Impl.RG
