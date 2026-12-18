-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The native (C.3) profile on the adapted infrared coordinates

§5.4.1 [`sec:infrared-scales`]. The CDF is smooth because the
integrand is zero beyond the clipping endpoints. The radial chart
then has a neighborhood on which it is constant around the origin.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter MeasureTheory
open scoped ContDiff Topology

open TiltedIsing.Impl.Reference.GMT17NativeShell

private theorem nativeBump_contDiff : ContDiff ℝ ∞ bump := by
  unfold bump
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem nativeBump_zero (x : ℝ) (hx : x ≤ -1 ∨ 1 ≤ x) : bump x = 0 := by
  unfold bump
  apply expNegInvGlue.zero_of_nonpos
  rcases hx with hx | hx <;> nlinarith

private theorem nativeCdf_unclipped (x : ℝ) :
    cdf x = (∫ t in (-1 : ℝ)..x, bump t) / (∫ t in (-1 : ℝ)..1, bump t) := by
  have hzero (a b : ℝ) (hab : a ≤ b) (hz : ∀ t ∈ Set.Icc a b, t ≤ -1 ∨ 1 ≤ t) :
      (∫ t in a..b, bump t) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact fun t ht => nativeBump_zero t (hz t ht)
  unfold cdf clip
  congr 1
  rcases le_or_gt x (-1) with hx | hx
  · rw [max_eq_left ((min_le_right _ _).trans hx), intervalIntegral.integral_same,
      intervalIntegral.integral_symm, hzero x (-1) hx (fun _ ht => Or.inl ht.2), neg_zero]
  rcases le_or_gt x 1 with hx' | hx'
  · rw [min_eq_right hx', max_eq_right hx.le]
  · rw [min_eq_left hx'.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont := nativeBump_contDiff.continuous
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 1) (hcont.intervalIntegrable 1 x),
      hzero 1 x hx'.le (fun _ ht => Or.inr ht.1), add_zero]

private theorem nativeCdf_contDiff : ContDiff ℝ ∞ cdf := by
  have he : cdf = fun x => (∫ t in (-1 : ℝ)..x, bump t) / (∫ t in (-1 : ℝ)..1, bump t) :=
    funext nativeCdf_unclipped
  rw [he]
  apply ContDiff.div_const
  let I (x : ℝ) := ∫ t in (-1 : ℝ)..x, bump t
  have hcont := nativeBump_contDiff.continuous
  have hd (x : ℝ) : HasDerivAt I (bump x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-1) x)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hderiv : deriv I = bump := funext (fun x => (hd x).deriv)
  change ContDiff ℝ ∞ I
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
  | succ n =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv, hderiv]
    exact ⟨fun x => (hd x).differentiableAt, by simp, nativeBump_contDiff.of_le (by simp)⟩

/-- The (C.3) profile at the stated width is smooth across both gluing
circles and at the origin, where it is locally constant. -/
theorem nativeUnitProfile_contDiff : ContDiff ℝ ∞ unitProfile := by
  have hpi : 0 < Real.pi / 3 := by positivity
  have hformula (q : ℝ × ℝ) :
      unitProfile q = cdf ((Real.pi/2 - (Real.pi/3)*momentumNorm q)/width) :=
    theta_of_nonneg width_pos width_le_half_pi (mul_nonneg hpi.le (momentumNorm_nonneg _))
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q = 0
  · subst q
    have hopen : IsOpen {q : ℝ × ℝ | momentumNorm q < 1} :=
      isOpen_lt (by fun_prop [momentumNorm]) continuous_const
    have hmem : (0 : ℝ × ℝ) ∈ {q : ℝ × ℝ | momentumNorm q < 1} := by
      simp [momentumNorm]
    apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (1 : ℝ))
    filter_upwards [hopen.mem_nhds hmem] with q hq
    unfold unitProfile
    apply (theta_one_iff width_pos width_le_half_pi
      (mul_nonneg hpi.le (momentumNorm_nonneg _))).mpr
    have hq' : momentumNorm q < 1 := hq
    unfold width
    nlinarith only [mul_le_mul_of_nonneg_left hq'.le hpi.le]
  · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
      by_contra! hn
      apply hq
      have h₁ : q.1 ^ 2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      have h₂ : q.2 ^ 2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      exact Prod.ext (sq_eq_zero_iff.mp h₁) (sq_eq_zero_iff.mp h₂)
    have hn : ContDiffAt ℝ ∞ momentumNorm q :=
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt hpos.ne'
    rw [show unitProfile = fun x => cdf ((Real.pi/2 - (Real.pi/3)*momentumNorm x)/width)
      from funext hformula]
    exact nativeCdf_contDiff.contDiffAt.comp q
      ((contDiffAt_const.sub (contDiffAt_const.mul hn)).div_const _)

/-- The adapted low-pass profile of (C.3) on the existing two-zero
coordinate map and scale. §5.4.1 [`sec:infrared-scales`]. -/
@[expose] noncomputable def nativeAdaptedInfraredCutoff (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  unitProfile (D.A ((infraredScale D.shell j)⁻¹ • q))

/-- The native low-pass profile has the same support and plateau radii
in adapted coordinates as the existing source chart. -/
theorem nativeAdaptedInfraredCutoff_spec (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ContDiff ℝ ∞ (nativeAdaptedInfraredCutoff D j) ∧
    (∀ q, momentumNorm (D.A ((infraredScale D.shell j)⁻¹ • q)) ≤ 1 →
      nativeAdaptedInfraredCutoff D j q = 1) ∧
    (∀ q, 2 ≤ momentumNorm (D.A ((infraredScale D.shell j)⁻¹ • q)) →
      nativeAdaptedInfraredCutoff D j q = 0) := by
  have hp : 0 < Real.pi / 3 := by positivity
  refine ⟨nativeUnitProfile_contDiff.comp (D.A.contDiff.comp (contDiff_id.const_smul _)), ?_, ?_⟩
  · intro q hq
    unfold nativeAdaptedInfraredCutoff unitProfile
    apply (theta_one_iff width_pos width_le_half_pi
      (mul_nonneg hp.le (momentumNorm_nonneg _))).mpr
    unfold width
    nlinarith only [mul_le_mul_of_nonneg_left hq hp.le]
  · intro q hq
    unfold nativeAdaptedInfraredCutoff unitProfile
    apply theta_zero width_pos width_le_half_pi
    unfold width
    nlinarith only [mul_le_mul_of_nonneg_left hq hp.le]

end TiltedIsing.Impl.RG.Weak51

