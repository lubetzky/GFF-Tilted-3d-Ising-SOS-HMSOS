-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TiltedIsing.Impl.RG.InfraredShellInstanceComposition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Gevrey-2 estimates for the density and cumulative integral of Appendix C

Use the flat-exponential estimate composed with the quadratic
(1-x^2). The cumulative integral has this density as its derivative,
including at both ends of the transition. -/

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG

theorem bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump
  fun_prop

private theorem bump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 2
  simpa [sq_abs] using sub_nonpos.mpr h

private theorem bump_inner_bound (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    ‖iteratedDeriv n bump x‖ ≤
      (9 * (3 * ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ + 1)) ^ n *
        (n.factorial : ℝ) ^ 2 := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let h : ℝ × ℝ → ℝ := fun p => 1 - p.1 ^ 2
  let L := fst.smulRight ((-2 : ℝ) • fst)
  have hs : ContDiff ℝ ∞ h := by dsimp [h]; fun_prop
  have hd (q : ℝ × ℝ) : fderiv ℝ h q = L q := by
    have hh := (hasFDerivAt_const (c := (1 : ℝ)) q).sub (fst.hasFDerivAt.pow 2)
    change fderiv ℝ ((fun _ : ℝ × ℝ => (1 : ℝ)) - fun p => fst p ^ 2) q = L q
    rw [hh.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    simp [L, fst]
    ring
  let I := ContinuousLinearMap.inl ℝ ℝ ℝ
  let g : ℝ × ℝ → ℝ := fun p => expNegInvGlue (h p)
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp hs
  have hq : ‖I x‖ ≤ 2 := by
    have h' : ‖I x‖ = |x| := by simp [I, Prod.norm_def, Real.norm_eq_abs]
    rw [h']
    linarith
  have hbound := shellGlue_quadratic_iteratedFDeriv_bound h hs L hd (I x) hq n 0
  simp only [iteratedDeriv_zero, pow_zero, one_mul, Nat.add_zero] at hbound
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he : bump = g ∘ I := rfl
  rw [he, I.iteratedFDeriv_comp_right (hg.of_le (by simp :
    (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ..
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hI) (norm_nonneg _)).trans
    (by simpa only [mul_one, L, fst] using hbound)

/-- Appendix C density with constants uniform on the whole real line. -/
theorem bump_gevrey :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n x,
      ‖iteratedDeriv n bump x‖ ≤ B ^ n * (n.factorial : ℝ) ^ 2 := by
  refine ⟨9 * (3 * ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ + 1), by nlinarith [norm_nonneg ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))], ?_⟩
  intro n x
  rcases le_or_gt |x| 1 with hx | hx
  · exact bump_inner_bound n x hx
  have hz : bump =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact bump_eq_zero hy.le
  rw [hz.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero, norm_zero]
  positivity

private theorem integral_bump_eq_clip (x : ℝ) :
    (∫ t in (-1 : ℝ)..x, bump t) = ∫ t in (-1 : ℝ)..clip x, bump t := by
  have hb := bump_smooth.continuous
  rcases lt_or_ge x (-1) with hx | hx
  · have hc : clip x = -1 := by unfold clip; rw [min_eq_right (by linarith), max_eq_left hx.le]
    rw [hc, intervalIntegral.integral_same]
    calc
      _ = ∫ _ in (-1 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_ge hx.le]
        intro t ht
        exact bump_eq_zero (by linarith [ht.2, neg_le_abs t])
      _ = _ := by simp
  rcases le_or_gt x 1 with hy | hy
  · rw [clip, min_eq_right hy, max_eq_right hx]
  have hc : clip x = 1 := by unfold clip; rw [min_eq_left hy.le, max_eq_right (by norm_num)]
  rw [hc, ← intervalIntegral.integral_add_adjacent_intervals (hb.intervalIntegrable (-1) 1)
    (hb.intervalIntegrable 1 x)]
  have hz : (∫ t in (1 : ℝ)..x, bump t) = 0 := by
    calc
      _ = ∫ _ in (1 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hy.le]
        intro t ht
        exact bump_eq_zero (ht.1.trans (le_abs_self t))
      _ = _ := by simp
  simp [hz]

/-- The normalized cumulative integral can be differentiated at every endpoint. -/
theorem cdf_hasDerivAt (x : ℝ) :
    HasDerivAt cdf (bump x / (∫ t in (-1 : ℝ)..1, bump t)) x := by
  have he : cdf = fun x : ℝ => (∫ t in (-1 : ℝ)..x, bump t) /
      (∫ t in (-1 : ℝ)..1, bump t) := by
    funext y
    rw [cdf, integral_bump_eq_clip y]
  have hb := bump_smooth.continuous
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable (-1) x)
    hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).div_const _

theorem cdf_smooth : ContDiff ℝ ∞ cdf := by
  have hd : deriv cdf = fun x => bump x / (∫ t in (-1 : ℝ)..1, bump t) :=
    funext fun x => (cdf_hasDerivAt x).deriv
  apply contDiff_all_iff_nat.mpr
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (cdf_hasDerivAt x).continuousAt)
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv, hd]
    exact ⟨fun x => (cdf_hasDerivAt x).differentiableAt, by simp,
      (bump_smooth.div_const _).of_le (by simp)⟩

/-- The normalized cumulative integral satisfies the scalar bound in (C.1). -/
theorem cdf_gevrey :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ n x,
      ‖iteratedDeriv n cdf x‖ ≤ A * B ^ n * (n.factorial : ℝ) ^ 2 := by
  obtain ⟨B, hB, hb⟩ := bump_gevrey
  let M : ℝ := ∫ t in (-1 : ℝ)..1, bump t
  let A := max 1 |M⁻¹|
  refine ⟨A, B, le_max_left _ _, hB, fun n x => ?_⟩
  cases n with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (cdf_range x).1]
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using
      (cdf_range x).2.trans (show 1 ≤ A from le_max_left _ _)
  | succ n =>
    have hd : deriv cdf = M⁻¹ • bump := by
      funext y
      simp [(cdf_hasDerivAt y).deriv, M, div_eq_inv_mul, Pi.smul_apply]
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs]
    rw [mul_assoc]
    apply mul_le_mul (show |M⁻¹| ≤ A from le_max_right _ _) _ (norm_nonneg _)
      (zero_le_one.trans (show 1 ≤ A from le_max_left _ _))
    apply (hb n x).trans
    have hpow : B ^ n ≤ B ^ (n + 1) := pow_le_pow_right₀ hB (by omega)
    have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    gcongr

end TiltedIsing.Impl.Reference.GMT17Native
