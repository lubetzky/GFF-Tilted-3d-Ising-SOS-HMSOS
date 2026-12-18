-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import TiltedIsing.Impl.Reference.MarkedLine
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import Mathlib.Tactic

/-! # Dependence of plane covariance entries on the incoming ratio -/

public section

open MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The differentiated inverse Fourier line is Lipschitz in the incoming
ratio on the guarded disc, with a constant independent of displacement. -/
theorem planeLineInterpolation_sub_le_incomingRatio
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Bool) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g g' : ℂ,
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖nativeStepRatio D g' j‖ ≤ 1/2 →
      ∀ x, ‖shellInverseFourierInterpolation (planeLineMult D g j w a b) x -
        shellInverseFourierInterpolation (planeLineMult D g' j w a b) x‖ ≤
        C * ‖nativeStepRatio D g j - nativeStepRatio D g' j‖ := by
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let flavor : ℤˣ := if w then 1 else -1
  let m₀ (q : ℝ × ℝ) := infraredMomentumPower a b (-q) * P.shellMultiplier c j 0 flavor (-q)
  let h (q : ℝ × ℝ) := ‖m₀ q‖
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hhc : HasCompactSupport m₀ :=
    ((P.hasCompactSupport_shellMultiplier c (packet7InitialRadius_pos D) j 0 flavor).comp_homeomorph
      (Homeomorph.neg (ℝ × ℝ))).mul_left
  have hcont : Continuous m₀ :=
    (((infraredMomentumPower_contDiff a b).continuous.comp continuous_neg).mul
      ((P.contDiff_shellMultiplier c (packet7InitialRadius_pos D) j
        (z := 0) (by norm_num) flavor).continuous.comp continuous_neg))
  have hI : Integrable h μ := (hcont.integrable_of_hasCompactSupport hhc).norm
  let k : ℝ := ((2 * Real.pi)^2)⁻¹
  have hk : 0 ≤ k := by positivity
  refine ⟨k * (4 * ∫ q, h q ∂μ), by positivity, ?_⟩
  intro g g' hg hg' x
  have hM (g : ℂ) (hg : ‖nativeStepRatio D g j‖ ≤ 1/2) :
      Integrable (planeLineMult D g j w a b) :=
    (contDiff_planeLineMult D g j hg w a b).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_planeLineMult D g j w a b)
  let z := nativeStepRatio D g j
  let z' := nativeStepRatio D g' j
  have hpt (q : ℝ × ℝ) :
      ‖planeLineMult D g j w a b q - planeLineMult D g' j w a b q‖ ≤ 4 * ‖z - z'‖ * h q := by
    simp only [planeLineMult, ← mul_sub, norm_mul, h, m₀]
    have ht := norm_shellMultiplier_sub_le_ratio_mark P c j hg hg' flavor (-q)
    calc
      _ ≤ ‖infraredMomentumPower a b (-q)‖ * (4 * ‖z - z'‖ *
        ‖P.shellMultiplier c j 0 flavor (-q)‖) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ = _ := by ring
  rw [← congrFun (shellInverseFourierInterpolation_sub (hM g hg) (hM g' hg')) x]
  unfold shellInverseFourierInterpolation
  rw [norm_smul, Real.norm_of_nonneg hk]
  have hb := norm_integral_le_of_norm_le ((hI.const_mul (4 * ‖z - z'‖))) (f := fun q =>
    (planeLineMult D g j w a b q - planeLineMult D g' j w a b q) *
      Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ)))
    (ae_of_all μ fun q => by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal]
      simpa only [mul_one] using hpt q)
  rw [integral_const_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb hk).trans_eq (by ring)

/-- The signed plane covariance entry at fixed placements varies
Lipschitz-continuously with the incoming ratio. -/
theorem nativeSquarePlanarPlacementCovariance_sub_le_incomingRatio
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (d e : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g g' : ℂ),
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖nativeStepRatio D g' j‖ ≤ 1/2 →
      ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
        (ds es : Fin q → List (Fin 2)) (i k : Fin q), ds i = d → es k = e →
        ‖nativeSquarePlanarPlacementCovariance D g j χ ψ u v ds es i k -
          nativeSquarePlanarPlacementCovariance D g' j χ ψ u v ds es i k‖ ≤
          C * ‖nativeStepRatio D g j - nativeStepRatio D g' j‖ := by
  let a := d.count 0 + e.count 0
  let b := d.count 1 + e.count 1
  obtain ⟨C₀, hC₀, h₀⟩ := planeLineInterpolation_sub_le_incomingRatio D j false a b
  obtain ⟨C₁, hC₁, h₁⟩ := planeLineInterpolation_sub_le_incomingRatio D j true a b
  let C := ‖planeLineConst D d e‖ * max C₀ C₁
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (hC₀.trans (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro g g' hg hg' q χ ψ u v ds es i k hd he
  by_cases hcolor : χ i = ψ k
  · rw [nativeSquarePlanarPlacementCovariance_apply_of_eq D g j hg χ ψ u v ds es i k hcolor,
      nativeSquarePlanarPlacementCovariance_apply_of_eq D g' j hg' χ ψ u v ds es i k hcolor,
      hd, he, ← mul_sub, norm_mul]
    change _ ≤ (‖planeLineConst D d e‖ * max C₀ C₁) *
      ‖nativeStepRatio D g j - nativeStepRatio D g' j‖
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    cases hχ : χ i
    · exact (h₀ g g' hg hg' _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h₁ g g' hg hg' _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, ite_eq_right hcolor, sub_self, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

end TiltedIsing.Impl.Reference.Packet7R1
