-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarShellGram
import Mathlib.Tactic

/-! # Planar shell multiplier mass

The two-dimensional dilation of the reference multiplier gives one power of
the shell scale in its momentum-space mass.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The planar shell multiplier has exactly the expected mass scaling. -/
theorem referencePlanar_shell_integral_norm_rescale (j : ℤ) (b : Bool) :
    (∫ q, ‖referenceDensityShellProfilePropagator j b q‖) =
      (2 : ℝ) ^ j * ∫ q, ‖referenceDensityShellProfilePropagator 0 b q‖ := by
  let s : ℝ := (2 : ℝ) ^ (-j)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : (fun q => ‖referenceDensityShellProfilePropagator j b q‖) =
      fun q => s * ‖referenceDensityShellProfilePropagator 0 b (s • q)‖ := by
    funext q
    rw [referenceDensityShellProfilePropagator_rescale]
    simp [s, norm_mul, abs_of_pos hs]
  rw [he, integral_const_mul]
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖referenceDensityShellProfilePropagator 0 b q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  rw [hscale]
  simp only [smul_eq_mul]
  have hi : s⁻¹ = (2 : ℝ) ^ j := by
    simp [s, zpow_neg]
  rw [← hi]
  field_simp

/-- One positive constant bounds the normalized multiplier mass for both
chiralities at every shell scale. -/
theorem referencePlanar_shell_normalized_mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, ∀ b : Bool,
      (∫ q, ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        referenceDensityShellProfilePropagator j b q‖) ≤ C * (2 : ℝ) ^ j := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let M : Bool → ℝ := fun b => ∫ q, ‖referenceDensityShellProfilePropagator 0 b q‖
  let C := N * (max (M false) (M true) + 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : ∀ b, 0 ≤ M b := fun b => integral_nonneg (fun _ => norm_nonneg _)
  have hC : 0 < C := by dsimp [C]; have := hM false; have := le_max_left (M false) (M true); positivity
  refine ⟨C, hC, ?_⟩
  intro j b
  have hs : 0 ≤ (2 : ℝ) ^ j := by positivity
  have hb : M b ≤ max (M false) (M true) + 1 := by
    cases b
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hn : (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) = (N : ℂ) := by simp [N]
  rw [hn]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  rw [integral_const_mul, referencePlanar_shell_integral_norm_rescale]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hs) hN.le
  dsimp [C, M] at hh ⊢
  nlinarith [hh]

/-- The planar occurrence Gram vectors have a common square-root shell
scale bound, uniformly in positions and chirality labels. -/
theorem referencePlanar_shellOccurrence_uniform_gram :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (m : ℕ)
      (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ),
      let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
      ∃ U V : Fin m → H,
        (∀ i k, (if χ i = ψ k then
          -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator j (χ i))
            (-(x i - y k)) else 0) = ⟪U i, V k⟫_ℂ) ∧
        (∀ i, ‖U i‖ ≤ Real.sqrt (C * (2 : ℝ) ^ j)) ∧
        (∀ i, ‖V i‖ ≤ Real.sqrt (C * (2 : ℝ) ^ j)) := by
  obtain ⟨C, hC, hb⟩ := referencePlanar_shell_normalized_mass_bound
  refine ⟨C, hC, ?_⟩
  intro j m χ ψ x y
  apply referencePlanar_shellOccurrence_gram_bounded j χ ψ x y
  · exact Real.sqrt_nonneg _
  · intro b
    rw [Real.sq_sqrt (mul_nonneg hC.le (by positivity))]
    exact hb j b

end TiltedIsing.Impl.RG
