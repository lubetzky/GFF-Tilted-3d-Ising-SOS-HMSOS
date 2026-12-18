-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceShellDifference
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Weighted displacement difference for a continuous shell row -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ENNReal

/-- A stretched-exponential derivative bound on a continuous shell row
gives a first-difference bound at a displaced pair of sites. The exponential
cost of the displacement is explicit, so it can be paid out of the source
endpoint's spatial reserve (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceShellRow_sub_le_of_fderiv
    {f : ℂ → ℂ} {s c A : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hf : Differentiable ℝ f)
    (hdecay : ∀ z, ‖fderiv ℝ f z‖ ≤ A * Real.exp (-c * Real.sqrt (s * ‖z‖)))
    (x y : ℂ) :
    ‖f (x + y) - f x‖ ≤
      (A * ‖y‖ * Real.exp (c * Real.sqrt (s * ‖y‖))) *
        Real.exp (-c * Real.sqrt (s * ‖x‖)) := by
  have hsegment (z : ℂ) (hz : z ∈ segment ℝ x (x + y)) : ‖x - z‖ ≤ ‖y‖ := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hline : AffineMap.lineMap x (x + y) t = x + t • y := by
      rw [AffineMap.lineMap_apply_module, smul_add, ← add_assoc, ← add_smul]
      rw [sub_add_cancel, one_smul]
    rw [hline, show x - (x + t • y) = -(t • y) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg y) ht.2
  have hmaster (z : ℂ) (hz : z ∈ segment ℝ x (x + y)) :
      Real.sqrt (s * ‖x‖) ≤ Real.sqrt (s * ‖z‖) + Real.sqrt (s * ‖y‖) := by
    have hx : ‖x‖ ≤ ‖z‖ + ‖y‖ := calc
      ‖x‖ = ‖z + (x - z)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖x - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ‖y‖ := by gcongr; exact hsegment z hz
    rw [Real.sqrt_le_left (by positivity)]
    have hsqz := Real.sq_sqrt (mul_nonneg hs (norm_nonneg z))
    have hsqy := Real.sq_sqrt (mul_nonneg hs (norm_nonneg y))
    have hx' := mul_le_mul_of_nonneg_left hx hs
    nlinarith [mul_nonneg (Real.sqrt_nonneg (s * ‖z‖)) (Real.sqrt_nonneg (s * ‖y‖))]
  have hb (z : ℂ) (hz : z ∈ segment ℝ x (x + y)) :
      ‖fderiv ℝ f z‖ ≤ A * Real.exp
        (-c * Real.sqrt (s * ‖x‖) + c * Real.sqrt (s * ‖y‖)) := by
    refine (hdecay z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    linarith [mul_le_mul_of_nonneg_left (hmaster z hz) hc]
  have hcv : Convex ℝ (segment ℝ x (x + y)) := convex_segment x (x + y)
  have h := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) hb (left_mem_segment ℝ x (x + y)) (right_mem_segment ℝ x (x + y))
  rw [show x + y - x = y by abel, Real.exp_add] at h
  refine h.trans_eq ?_
  ring

/-- The actual integer sampling of a continuous row retains the first
difference in its exponentially weighted spatial sum. The bound uses the
two-dimensional counting factor at scale `s`; the displacement is paid
once, before summing the line (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellRow_weightedDifference_of_fderiv (c S : ℝ) (hc : 0 < c) (hS : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s A : ℝ), 0 < s → s ≤ S → 0 ≤ A →
      ∀ (f : ℂ → ℂ), Differentiable ℝ f →
      (∀ z, ‖fderiv ℝ f z‖ ≤ A * Real.exp (-c * Real.sqrt (s * ‖z‖))) →
      ∀ u : ℤ × ℤ,
        let g (x : ℤ × ℤ) := f (jetShellSite x + jetShellSite u) - f (jetShellSite x)
        Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
          (s * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
        infraredWeightedL1 s c g ≤
          K * (A * ‖jetShellSite u‖ * Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖))) / s ^ 2 := by
  obtain ⟨K, hK, hcount⟩ := infraredWeightedL1_le_of_decay c S hc hS
  refine ⟨K, hK, fun s A hs hsS hA f hf hdecay u => ?_⟩
  let B := A * ‖jetShellSite u‖ * Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖))
  apply hcount s B hs hsS (by dsimp [B]; positivity)
  intro x
  have h := norm_sourceShellRow_sub_le_of_fderiv hs.le hc.le hA hf hdecay
    (jetShellSite x) (jetShellSite u)
  change ‖f (jetShellSite x + jetShellSite u) - f (jetShellSite x)‖ ≤
    B * Real.exp (-c * Real.sqrt (s * momentumNorm ((jetShellSite x).re, (jetShellSite x).im)))
  rw [jetKernelOneStep_momentumNorm]
  exact h

/-- Moving either spectral Gram vector gains the support radius times
the displacement in its original Hilbert norm. The vector can already
contain derivative multipliers and the spectral square root or its
phase-carrying factor (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_sourceShellGramPhase_sub_le
    {μ : Measure ℂ} (f : ℂ → ℂ) (hf : MemLp f 2 μ)
    (w : Fin 2) (x y : ℤ × ℤ) {R : ℝ}
    (hsupp : ∀ᵐ q ∂μ, f q ≠ 0 → ‖q‖ ≤ R) :
    let modulate (v : ℤ × ℤ) (q : ℂ) := jetShellPhase (jetBlackLabel w) q (jetShellSite v) * f q
    ∃ hmod : ∀ v, MemLp (modulate v) 2 μ,
      ‖(hmod x).toLp (modulate x) - (hmod y).toLp (modulate y)‖ ≤
        R * ‖jetShellSite x - jetShellSite y‖ * ‖hf.toLp f‖ := by
  intro modulate
  have hmod (v : ℤ × ℤ) : MemLp (modulate v) 2 μ := by
    have hphase : Continuous (fun q => jetShellPhase (jetBlackLabel w) q (jetShellSite v)) := by
      unfold jetShellPhase
      fun_prop
    apply hf.of_le_mul (c := 1) (hphase.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun q => by
      rw [Pi.mul_apply, norm_mul, jetShellPhase, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine ⟨hmod, ?_⟩
  rw [← (hmod x).toLp_sub (hmod y)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [((hmod x).sub (hmod y)).coeFn_toLp, hf.coeFn_toLp, hsupp] with q hq hqf hs
  rw [hq, hqf]
  change ‖jetShellPhase (jetBlackLabel w) q (jetShellSite x) * f q -
    jetShellPhase (jetBlackLabel w) q (jetShellSite y) * f q‖ ≤ _
  rw [← sub_mul, norm_mul]
  by_cases hz : f q = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right
    ((norm_jetShellBlackPhase_sub_le w q x y).trans
      (mul_le_mul_of_nonneg_right (hs hz) (norm_nonneg _))) (norm_nonneg _)

/-! ## Statement

The spatial summation uses the continuous shell's directional derivative
with decay at each site. On the segment from the original to the shifted position the
decay exponent can lose at most the displayed displacement cost. The
weighted lattice bound applies to the actual difference row before
taking products of bounded rows in a tree. Verification of the uniform
continuous derivative bound for the normalized physical shell is the
remaining spectral input.
-/

end TiltedIsing.Impl.RG
