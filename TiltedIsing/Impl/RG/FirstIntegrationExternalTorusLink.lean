-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalCutoff
public import TiltedIsing.Impl.RG.FirstIntegrationFastBoundary
import Mathlib.Tactic

/-! # External chart Fourier integrals agree with the torus convention

For the source's sufficiently small cutoffs (Step 1 of the proof of Proposition 5.12 [`st:first-external`]), both
chart supports lie in the interior of the fundamental momentum square.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The Euclidean-chart cutoff vanishes outside the fundamental square
at the explicit admissible scale. -/
theorem firstIntegrationExternalCutoffSymbol_zero_off_square (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (d : ℝ) (hd : 0 < d) (hsmall : d < firstIntegrationBoundaryScale w)
    (k : ℝ × ℝ) (hk : k ∉ momentumSquare) :
    firstIntegrationExternalCutoffSymbol w ζ d k = 0 := by
  have hknorm : Real.pi < ‖k‖ := by
    apply lt_of_not_ge
    intro hn
    apply hk
    have hx : |k.1| ≤ Real.pi := (le_max_left |k.1| |k.2|).trans hn
    have hy : |k.2| ≤ Real.pi := (le_max_right |k.1| |k.2|).trans hn
    exact ⟨abs_le.mp hx,abs_le.mp hy⟩
  have hd' : 2*d+max (liquidRootAngle₁ w) (liquidRootAngle₂ w) < Real.pi := by
    unfold firstIntegrationBoundaryScale at hsmall
    linarith
  have hr := firstIntegration_liquidRoot_norm w
  have hz (p : ℝ × ℝ) (hp : ‖p‖ = max (liquidRootAngle₁ w) (liquidRootAngle₂ w)) :
      firstIntegrationRescaledSymbol ζ d 0 p k = 0 := by
    have hh : 2*d < ‖k-p‖ := by
      have hh := norm_sub_norm_le k p
      rw [hp] at hh
      linarith
    have hζk : ζ (d⁻¹ • (k-p)) = 0 := by
      by_contra hn
      have hu : ‖d⁻¹ • (k-p)‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hs hn
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)] at hu
      have hv := (inv_mul_le_iff₀ hd).mp hu
      linarith
    simp [firstIntegrationRescaledSymbol,hζk]
  simp only [firstIntegrationExternalCutoffSymbol,hz _ hr.1,hz _ hr.2,add_zero]

/-- The actual external kernel is the source normalized torus Fourier
inverse, with no convention change or unproved extension. -/
theorem firstIntegrationExternalKernel_eq_normalizedInverse (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (d : ℝ) (hd : 0 < d) (hsmall : d < firstIntegrationBoundaryScale w)
    (j : Fin 2) (x : ℤ × ℤ) :
    firstIntegrationExternalKernel w ζ d j x = normalizedFourierInverse
      (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ d k) x := by
  symm
  apply firstIntegration_normalizedInverse_eq
  intro k hk
  rw [firstIntegrationExternalCutoffSymbol_zero_off_square w hs d hd hsmall k hk,mul_zero]

end TiltedIsing.Impl.RG
