-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
public import TiltedIsing.Impl.RG.FirstIntegrationExternalTorusLink
public import TiltedIsing.Impl.RG.PhysicalDispersion
import Mathlib.Tactic

/-! # Periodizing the actual external cutoff

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The compact plane charts are periodically extended;
the torus Fourier kernel and its two convolution estimates are preserved.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

private theorem centeredFloor_zero (x : ℝ) (hx : -Real.pi ≤ x) (hx' : x < Real.pi) :
    ⌊(x+Real.pi)/(2*Real.pi)⌋ = (0:ℤ) := by
  rw [Int.floor_eq_zero_iff]
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]
    linarith

private theorem centeredFloor_pi :
    ⌊(Real.pi+Real.pi)/(2*Real.pi)⌋ = (1:ℤ) := by
  have h : (Real.pi+Real.pi)/(2*Real.pi) = (1:ℝ) := by
    field_simp
    ring
  rw [h]
  norm_num

/-- Centering preserves every plane function which vanishes at and beyond
the boundary of the fundamental square. -/
theorem firstStepFamily_centered_eq_on_square (f : ℝ × ℝ → ℂ)
    (hf : ∀ k, Real.pi ≤ ‖k‖ → f k = 0)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    f (physicalTorusChartDifference k 0) = f k := by
  have hx : -Real.pi ≤ k.1 ∧ k.1 ≤ Real.pi := hk.1
  have hy : -Real.pi ≤ k.2 ∧ k.2 ≤ Real.pi := hk.2
  by_cases h1 : k.1 = Real.pi
  · have hknorm : Real.pi ≤ ‖k‖ := by
      rw [Prod.norm_def]
      exact (by simpa [h1, Real.norm_eq_abs, Real.pi_pos.le] using
        (le_max_left ‖k.1‖ ‖k.2‖))
    have hc : (physicalTorusChartDifference k 0).1 = -Real.pi := by
      simp only [physicalTorusChartDifference, Prod.fst_zero, sub_zero, h1, centeredFloor_pi]
      push_cast
      ring
    have hcnorm : Real.pi ≤ ‖physicalTorusChartDifference k 0‖ := by
      rw [Prod.norm_def]
      have hh := le_max_left ‖(physicalTorusChartDifference k 0).1‖
        ‖(physicalTorusChartDifference k 0).2‖
      simpa [hc, Real.norm_eq_abs, Real.pi_pos.le] using hh
    rw [hf _ hknorm, hf _ hcnorm]
  · by_cases h2 : k.2 = Real.pi
    · have hknorm : Real.pi ≤ ‖k‖ := by
        rw [Prod.norm_def]
        simpa [h2, Real.norm_eq_abs, Real.pi_pos.le] using (le_max_right ‖k.1‖ ‖k.2‖)
      have hc : (physicalTorusChartDifference k 0).2 = -Real.pi := by
        simp only [physicalTorusChartDifference, Prod.snd_zero, sub_zero, h2, centeredFloor_pi]
        push_cast
        ring
      have hcnorm : Real.pi ≤ ‖physicalTorusChartDifference k 0‖ := by
        rw [Prod.norm_def]
        have hh := le_max_right ‖(physicalTorusChartDifference k 0).1‖
          ‖(physicalTorusChartDifference k 0).2‖
        simpa [hc, Real.norm_eq_abs, Real.pi_pos.le] using hh
      rw [hf _ hknorm, hf _ hcnorm]
    · have hfloor1 := centeredFloor_zero k.1 hx.1 (lt_of_le_of_ne hx.2 h1)
      have hfloor2 := centeredFloor_zero k.2 hy.1 (lt_of_le_of_ne hy.2 h2)
      have heq : physicalTorusChartDifference k 0 = k := by
        ext <;> simp [physicalTorusChartDifference, hfloor1, hfloor2]
      rw [heq]

/-- Periodic extension of the external cutoff from the fundamental square. -/
noncomputable def firstStepFamilyPeriodicExternal (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (k : ℝ × ℝ) : ℂ :=
  firstIntegrationExternalCutoffSymbol w ζ d (physicalTorusChartDifference k 0)

/-- The compact external charts vanish also on the boundary at an admissible scale. -/
theorem firstStepFamily_external_zero_boundary (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    {d : ℝ} (hd : 0 < d) (hsmall : d < firstIntegrationBoundaryScale w)
    (k : ℝ × ℝ) (hk : Real.pi ≤ ‖k‖) :
    firstIntegrationExternalCutoffSymbol w ζ d k = 0 := by
  have hscale : 2*d+max (liquidRootAngle₁ w) (liquidRootAngle₂ w) < Real.pi := by
    unfold firstIntegrationBoundaryScale at hsmall
    linarith
  have hr := firstIntegration_liquidRoot_norm w
  have hz (p : ℝ × ℝ) (hp : ‖p‖ = max (liquidRootAngle₁ w) (liquidRootAngle₂ w)) :
      firstIntegrationRescaledSymbol ζ d 0 p k = 0 := by
    have hfar : 2*d < ‖k-p‖ := by
      have hh := norm_sub_norm_le k p
      rw [hp] at hh
      linarith
    have hzero : ζ (d⁻¹ • (k-p)) = 0 := by
      by_contra hne
      have hh : ‖d⁻¹ • (k-p)‖ ≤ 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hs hne
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)] at hh
      have hh' := (inv_mul_le_iff₀ hd).mp hh
      linarith
    simp [firstIntegrationRescaledSymbol, hzero]
  simp only [firstIntegrationExternalCutoffSymbol, hz _ hr.1, hz _ hr.2, add_zero]

/-- Periodization preserves the normalized inverse Fourier transform, also after
multiplication by the original Kasteleyn symbol. -/
theorem firstStepFamily_periodicExternal_fourier (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    {d : ℝ} (hd : 0 < d) (hsmall : d < firstIntegrationBoundaryScale w)
    (j : Fin 2) (x : ℤ × ℤ) :
    firstIntegrationExternalKernel w ζ d j x = normalizedFourierInverse
      (fun k => (kasteleynSymbol w k)^(j:ℕ)*firstStepFamilyPeriodicExternal w ζ d k) x := by
  rw [firstIntegrationExternalKernel_eq_normalizedInverse w hs d hd hsmall]
  unfold normalizedFourierInverse
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with k
  by_cases hk : k ∈ momentumSquare
  · simp only [if_pos hk]
    rw [firstStepFamilyPeriodicExternal,
      firstStepFamily_centered_eq_on_square _ (firstStepFamily_external_zero_boundary w hs hd hsmall) k hk]
  · simp [hk]

end TiltedIsing.Impl.RG
