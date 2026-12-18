-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeSineLocalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TiltedIsing.External.Defs.GMT17NativeCovarianceLift
public import TiltedIsing.External.Defs.GMT17NativePlaneCovariance
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Central shell multiplier for the fixed-scale plane comparison

In (6.43)–(6.45), lift the shell in the centered Brillouin cell to the
momentum plane. Its support avoids the sine zeros. The normalized
Fourier integral can therefore be taken over the whole plane. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG Filter Set MeasureTheory
open scoped ContDiff Topology

theorem covarianceMultiplier_eq_lift (j : ℕ) (z : ℂ) (γ : Fin 4) {p : ℝ × ℝ}
    (h₁ : |p.1| ≤ Real.pi) (h₂ : |p.2| ≤ Real.pi) :
    covarianceMultiplier j z γ p = covarianceLift j z γ p := by
  have hπ : Real.pi < 7 * Real.pi / 6 := by linarith [Real.pi_pos]
  unfold covarianceMultiplier dressedShell covarianceLift
  rw [cutoff_eq_cutoffLift _ (h₁.trans_lt hπ) (h₂.trans_lt hπ),
    shell_eq_shellLift _ (h₁.trans_lt hπ) (h₂.trans_lt hπ)]

private theorem topFactor_range (x : ℝ) : 0 ≤ topFactor x ∧ topFactor x ≤ 1 := by
  unfold topFactor theta
  have h₁ := cdf_range ((x + Real.pi / 2) / width)
  have h₂ := cdf_range ((-x + Real.pi / 2) / width)
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
  calc
    _ ≤ 1 * cdf ((-x + Real.pi / 2) / width) := mul_le_mul_of_nonneg_right h₁.2 h₂.1
    _ ≤ 1 := by simpa only [one_mul] using h₂.2

private theorem cutoffLift_range (j : ℕ) (p : ℝ × ℝ) :
    0 ≤ cutoffLift j p ∧ cutoffLift j p ≤ 1 := by
  cases j with
  | zero =>
    rw [cutoffLift, topLift]
    have h₁ := topFactor_range p.1
    have h₂ := topFactor_range p.2
    refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
    calc
      _ ≤ 1 * topFactor p.2 := mul_le_mul_of_nonneg_right h₁.2 h₂.1
      _ ≤ 1 := by simpa only [one_mul] using h₂.2
  | succ j => exact cutoff_range (j + 1) p

private theorem cutoffLift_zero_of_axis (j : ℕ) {p : ℝ × ℝ}
    (hp : 2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2|) :
    cutoffLift j p = 0 := by
  cases j with
  | zero =>
    rw [cutoffLift, topLift]
    rcases hp with h | h <;> simp [topFactor_zero h]
  | succ j =>
    rw [cutoffLift, GMT17NativeShell.cutoff]
    have hr : 2 * Real.pi / 3 ≤ momentumNorm p := hp.elim
      (fun h => h.trans (coord_le_momentumNorm p).1)
      (fun h => h.trans (coord_le_momentumNorm p).2)
    have hpow : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    apply theta_zero width_pos width_le_half_pi
    unfold width
    nlinarith [mul_le_mul_of_nonneg_right hpow (momentumNorm_nonneg p)]

private theorem cutoffLift_one_of_norm_le (j : ℕ) {p : ℝ × ℝ}
    (hp : (2 : ℝ) ^ j * momentumNorm p ≤ Real.pi / 3) : cutoffLift j p = 1 := by
  cases j with
  | zero =>
    rw [cutoffLift, topLift]
    simp only [pow_zero, one_mul] at hp
    have h (x : ℝ) (hx : |x| ≤ Real.pi / 3) : topFactor x = 1 := by
      have he : topFactor |x| = topFactor x := by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, topFactor_even]
      rw [← he]
      exact (theta_one_iff width_pos width_le_half_pi (abs_nonneg x)).mpr
        (by unfold width; linarith)
    rw [h _ ((coord_le_momentumNorm p).1.trans hp),
      h _ ((coord_le_momentumNorm p).2.trans hp), one_mul]
  | succ j =>
    rw [cutoffLift, GMT17NativeShell.cutoff]
    exact (theta_one_iff width_pos width_le_half_pi
      (mul_nonneg (by positivity) (momentumNorm_nonneg p))).mpr (by unfold width; linarith)

/-- The central multiplier vanishes once either coordinate reaches the
outer radius of the top profile. -/
theorem covarianceLift_zero_of_axis (j : ℕ) (z : ℂ) (γ : Fin 4) {p : ℝ × ℝ}
    (hp : 2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2|) :
    covarianceLift j z γ p = 0 := by
  simp [covarianceLift, shellLift, cutoffLift_zero_of_axis _ hp]

private theorem covarianceLift_eventually_zero_at_origin (j : ℕ) (z : ℂ) (γ : Fin 4) :
    covarianceLift j z γ =ᶠ[𝓝 0] (fun _ => 0) := by
  have h : ∀ᶠ p : ℝ × ℝ in 𝓝 0, (2 : ℝ) ^ (j + 1) * momentumNorm p < Real.pi / 3 :=
    (isOpen_lt (by unfold momentumNorm; fun_prop) continuous_const).mem_nhds
      (by simpa [momentumNorm] using (show 0 < Real.pi / 3 by positivity))
  filter_upwards [h] with p hp
  have hj : (2 : ℝ) ^ j * momentumNorm p ≤ Real.pi / 3 := by
    rw [pow_succ] at hp
    nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) ^ j by positivity) (momentumNorm_nonneg p)]
  simp [covarianceLift, shellLift, cutoffLift_one_of_norm_le j hj,
    cutoffLift_one_of_norm_le (j + 1) hp.le]

private theorem sine_denominator_ne {p : ℝ × ℝ} (h₁ : |p.1| < Real.pi)
    (h₂ : |p.2| < Real.pi) (hp : p ≠ 0) (γ : Fin 4) :
    2 * dirac (plusChirality γ) (sineMomentum p) ≠ 0 := by
  refine mul_ne_zero (by norm_num) ?_
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hsin₁ : Real.sin p.1 = 0 := by
    simpa [dirac, sineMomentum] using him
  have hsin₂ : Real.sin p.2 = 0 := by
    cases hg : plusChirality γ <;> simpa [dirac, sineMomentum, hg] using hre
  exact hp (Prod.ext
    ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp h₁).1 (abs_lt.mp h₁).2).mp hsin₁)
    ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp h₂).1 (abs_lt.mp h₂).2).mp hsin₂))

/-- The small incoming ratio gives a smooth compactly supported
plane shell integrand, including the sine zeros of the unreduced symbol. -/
theorem covarianceLift_contDiff (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (γ : Fin 4) :
    ContDiff ℝ ∞ (covarianceLift j z γ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    exact contDiffAt_const.congr_of_eventuallyEq (covarianceLift_eventually_zero_at_origin j z γ)
  by_cases ho : |p.1| ≤ 2 * Real.pi / 3 ∧ |p.2| ≤ 2 * Real.pi / 3
  · have hπ : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    have hD := sine_denominator_ne (ho.1.trans_lt hπ) (ho.2.trans_lt hπ) hp γ
    have hc : 1 + z * (cutoffLift j p : ℂ) ≠ 0 := by
      intro he
      have hprod : z * (cutoffLift j p : ℂ) = -1 := eq_neg_of_add_eq_zero_right he
      have hnorm := congrArg norm hprod
      rw [norm_mul, norm_neg, norm_one, Complex.norm_real,
        Real.norm_of_nonneg (cutoffLift_range j p).1] at hnorm
      have := mul_le_mul_of_nonneg_left (cutoffLift_range j p).2 (norm_nonneg z)
      linarith
    have hχ : ContDiff ℝ ∞ (fun q => (cutoffLift j q : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (cutoffLift_gevrey j).1
    have hχ' : ContDiff ℝ ∞ (fun q => (cutoffLift (j + 1) q : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (cutoffLift_gevrey (j + 1)).1
    have hf : ContDiff ℝ ∞ (fun q => (shellLift j q : ℂ)) := by
      simpa only [shellLift, Complex.ofReal_sub] using hχ.sub hχ'
    have hDdiff : ContDiff ℝ ∞ (fun q => 2 * dirac (plusChirality γ) (sineMomentum q)) := by
      let w : ℂ := if plusChirality γ then 1 else -1
      have he : (fun q => 2 * dirac (plusChirality γ) (sineMomentum q)) =
          fun q : ℝ × ℝ => 2 * (-Complex.I * (Real.sin q.1 : ℂ) + w * (Real.sin q.2 : ℂ)) := by
        funext q
        cases hg : plusChirality γ <;> apply Complex.ext <;>
          simp [dirac, sineMomentum, w, hg, Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
      rw [he]
      have hk : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (Real.sin q.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)
      have hl : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (Real.sin q.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)
      exact contDiff_const.mul ((contDiff_const.mul hk).add (contDiff_const.mul hl))
    have hDen : ContDiffAt ℝ ∞ (fun q => 1 + z * (cutoffLift j q : ℂ)) p :=
      contDiffAt_const.add (contDiffAt_const.mul hχ.contDiffAt)
    unfold covarianceLift
    simpa only [div_eq_mul_inv] using
      (((hf.contDiffAt.mul contDiffAt_const).mul (hDen.fun_inv hc)).mul
        (hDdiff.contDiffAt.fun_inv hD))
  · have hv : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 2 * Real.pi / 3 ≤ |q.1| ∨ 2 * Real.pi / 3 ≤ |q.2| := by
      push Not at ho
      by_cases h₁ : |p.1| ≤ 2 * Real.pi / 3
      · filter_upwards [(isOpen_lt continuous_const
          (continuous_snd.abs)).mem_nhds (ho h₁)] with q hq using Or.inr hq.le
      · filter_upwards [(isOpen_lt continuous_const
          (continuous_fst.abs)).mem_nhds (lt_of_not_ge h₁)] with q hq using Or.inl hq.le
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hv] with q hq using covarianceLift_zero_of_axis j z γ hq

theorem covarianceLift_hasCompactSupport (j : ℕ) (z : ℂ) (γ : Fin 4) :
    HasCompactSupport (covarianceLift j z γ) := by
  let c := 2 * Real.pi / 3
  let K := (Icc (-c) c).prod (Icc (-c) c)
  have hs : Function.support (covarianceLift j z γ) ⊆ K := by
    intro p hp
    have h₁ : |p.1| ≤ c := le_of_not_ge fun h =>
      hp (covarianceLift_zero_of_axis j z γ (Or.inl h))
    have h₂ : |p.2| ≤ c := le_of_not_ge fun h =>
      hp (covarianceLift_zero_of_axis j z γ (Or.inr h))
    exact ⟨abs_le.mp h₁, abs_le.mp h₂⟩
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact K).of_isClosed_subset isClosed_closure
    (closure_minimal hs (isClosed_Icc.prod isClosed_Icc))

/-- The Fourier integral for the plane covariance is absolutely integrable
for every fixed scale and incoming ratio in the unit disc. -/
theorem planeCovariance_integrand_integrable (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    (γ : Fin 4) (x : Position) :
    Integrable (fun p : ℝ × ℝ => positionCharacter (-p) x * covarianceLift j z γ p) := by
  have hphase : Continuous (fun p : ℝ × ℝ => positionCharacter (-p) x) := by
    unfold positionCharacter
    fun_prop
  exact (hphase.mul (covarianceLift_contDiff j hz γ).continuous).integrable_of_hasCompactSupport
    (covarianceLift_hasCompactSupport j z γ).mul_left

end TiltedIsing.Impl.Reference.GMT17Native
