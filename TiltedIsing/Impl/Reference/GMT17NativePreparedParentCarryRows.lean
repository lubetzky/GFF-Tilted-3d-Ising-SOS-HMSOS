-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSampler
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLineDisplacement
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLineDisplacement
import Mathlib.Tactic

/-! # Spatial rows for the fractional cell offset -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff FourierTransform

private theorem carryCutoff_smooth (d : ℝ) :
    ContDiff ℝ ∞ (jetCircularSamplingCutoff d) :=
  (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
    (contDiff_id.const_smul _)

private theorem carryCutoff_compact {d : ℝ} (hd : 0 < d) :
    HasCompactSupport (jetCircularSamplingCutoff d) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * d))
  intro q hq
  have h := infraredExternalCutoffProfile_support
    (show d⁻¹ • q ∈ Function.support (fun p => (infraredExternalCutoffProfile p : ℂ)) from fun hz =>
      hq (by simpa only [jetCircularSamplingCutoff] using hz))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd)] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [mul_comm d 2] using (inv_mul_le_iff₀ hd).mp h

private theorem carryCutoff_jet_one_decay (a b : ℕ) (hab : a + b = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (d : ℝ), 0 < d → ∀ x : ℝ × ℝ,
      ‖shellMultiPartial (shellInverseFourierInterpolation (jetCircularSamplingCutoff d))
        (a, b) x‖ ≤ C * d ^ 3 * Real.exp (-c * Real.sqrt (d * momentumNorm x)) := by
  let f : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile q
  obtain ⟨hsm, A, B, hA, hB, hjet⟩ :=
    isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  have hj (i : Unit) (q : ℝ × ℝ) (u v : ℕ) :
      ‖shellMultiPartial f (u, v) q‖ ≤ A * B ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
      (Set.mem_univ q) u v).trans (hjet (u + v) q)
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_momentumPower_uniform_fourier_decay
    (fun _ : Unit => f) (fun _ => hsm) (fun _ => infraredExternalCutoffProfile_support)
    hA hB hj a b
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, fun d hd x => ?_⟩
  rw [shellInverseFourierInterpolation_multiPartial (carryCutoff_smooth d)
    (carryCutoff_compact hd) a b]
  have hs : (fun q => infraredMomentumPower a b q * jetCircularSamplingCutoff d q) =
      firstIntegrationRescaledSymbol (fun q => infraredMomentumPower a b q * f q) d 1 0 := by
    funext q
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [firstIntegrationRescaledSymbol, pow_one, sub_zero, infraredMomentumPower,
        jetCircularSamplingCutoff, f, Prod.smul_def, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, pow_zero, mul_one, one_mul] <;> field_simp <;> ring
  rw [hs, firstIntegrationRescaledSymbol_inverse _ d hd 1 0 x]
  simp only [momentumPairing, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact infrared_scaledInverse_bound hC hc (hdec ()) d hd 3 x

/-- At a fractional displacement the sampled row retains one power of
the sampling radius in the weighted lattice sum. This is the actual
difference of the two circular sampling rows on the original lattice. -/
theorem preparedParentCarry_shiftedRow_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (d : ℝ), 0 < d → d ≤ Real.pi / 2 → ∀ v : ℂ,
      let K := sourceShellJetInterpolation (jetCircularSamplingCutoff d) 0 0
      let row := fun x : ℤ × ℤ => K (jetShellSite x + v) - K (jetShellSite x)
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (d * momentumNorm (x.1, x.2))) * ‖row x‖) ∧
      infraredWeightedL1 d c row ≤ C * d * ‖v‖ * Real.exp (c * Real.sqrt (d * ‖v‖)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := carryCutoff_jet_one_decay 1 0 rfl
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := carryCutoff_jet_one_decay 0 1 rfl
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  obtain ⟨B, hB, hcount⟩ := infraredWeightedL1_le_of_decay c (Real.pi / 2) hc (by positivity)
  refine ⟨B * (2 * max C₁ C₂), c, by positivity, hc, ?_⟩
  intro d hd hπ v K row
  let A := 2 * max C₁ C₂ * d ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hsm := carryCutoff_smooth d
  have hcomp := carryCutoff_compact hd
  have hK : Differentiable ℝ K := sourceShellJetInterpolation_differentiable hsm hcomp 0 0
  have hdec (z : ℂ) : ‖fderiv ℝ K z‖ ≤ A * Real.exp (-c * Real.sqrt (d * ‖z‖)) := by
    let M := max C₁ C₂ * d ^ 3 * Real.exp (-c * Real.sqrt (d * ‖z‖))
    have hmono (C c' : ℝ) (hC : 0 ≤ C) (hC' : C ≤ max C₁ C₂) (hc' : c ≤ c') :
        C * d ^ 3 * Real.exp (-c' * Real.sqrt (d * ‖z‖)) ≤ M := by
      unfold M
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hC' (by positivity)
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg hc') (Real.sqrt_nonneg _)
      · positivity
      · positivity
    have hdec₁ : ‖sourceShellJetInterpolation (jetCircularSamplingCutoff d) 1 0 z‖ ≤ M := by
      refine (h₁ d hd (z.re, z.im)).trans ?_
      rw [jetKernelOneStep_momentumNorm]
      exact hmono C₁ c₁ hC₁.le (le_max_left _ _) (min_le_left _ _)
    have hdec₂ : ‖sourceShellJetInterpolation (jetCircularSamplingCutoff d) 0 1 z‖ ≤ M := by
      refine (h₂ d hd (z.re, z.im)).trans ?_
      rw [jetKernelOneStep_momentumNorm]
      exact hmono C₂ c₂ hC₂.le (le_max_right _ _) (min_le_right _ _)
    exact (norm_sourceShellJetInterpolation_fderiv_le hsm hcomp 0 0 z
      (by dsimp [M]; positivity) hdec₁ hdec₂).trans_eq (by dsimp [M, A]; ring)
  let P := A * ‖v‖ * Real.exp (c * Real.sqrt (d * ‖v‖))
  have h := hcount d P hd hπ (by dsimp [P]; positivity) row (by
    intro x
    have hdif := norm_sourceShellRow_sub_le_of_fderiv hd.le hc.le hA hK hdec (jetShellSite x) v
    rw [← jetKernelOneStep_momentumNorm (jetShellSite x)] at hdif
    exact hdif)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  dsimp only [P, A]
  field_simp
  <;> ring

end TiltedIsing.Impl.Reference.GMT17NativeShell
