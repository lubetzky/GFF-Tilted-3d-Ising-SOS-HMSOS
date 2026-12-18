-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Quantitative estimates for the flat exponential

The compact radial cutoff of §5.4.1 [`sec:infrared-scales`] needs factorial-square,
rather than merely smooth, bounds. These estimates supply the elementary
Cauchy bound for its flat-exponential building block.
-/

public section
open Set Metric Filter
open scoped Topology ContDiff
namespace TiltedIsing.Impl.RG

/-- Exponential damping absorbs a power with exactly one factorial. -/
theorem shellGlue_pow_mul_exp_neg_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    t ^ n * Real.exp (-t) ≤ (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp t ht n)
  calc
    _ ≤ (Real.exp t * (n.factorial : ℝ)) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_right_comm, ← Real.exp_add]; simp

/-- On the disk of relative radius one half about a positive real point,
the real part of the reciprocal is uniformly positive. -/
theorem shellGlue_inv_re_lower (x : ℝ) (hx : 0 < x) (z : ℂ)
    (hz : z ∈ closedBall (x : ℂ) (x / 2)) :
    2 / (9*x) ≤ (z⁻¹).re := by
  have hd : ‖z - (x : ℂ)‖ ≤ x / 2 := by simpa [dist_eq_norm] using hz
  have hr : x / 2 ≤ z.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (z-(x:ℂ))).trans hd)).1
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hn : ‖z‖ ≤ 3*x/2 := by
    calc
      ‖z‖ ≤ ‖z-(x:ℂ)‖ + ‖(x:ℂ)‖ := norm_le_norm_sub_add z (x:ℂ)
      _ ≤ 3*x/2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; linarith
  have hz0 : z ≠ 0 := by intro h; simp [h] at hr; linarith
  have hsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hsqbound : Complex.normSq z ≤ 9*x^2/4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [Complex.inv_re]
  apply (le_div_iff₀ hsq).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 9*x)).2
  nlinarith

/-- Uniform holomorphic derivative bounds at positive real points. The
radius shrinks proportionally to the distance to the gluing point. -/
theorem shellGlue_complex_iteratedDeriv_bound (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖iteratedDeriv n (fun z : ℂ => Complex.exp (-z⁻¹)) (x : ℂ)‖ ≤
      (n.factorial : ℝ) * Real.exp (-(2/(9*x))) / (x/2)^n := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity)
  · have hne (z : ℂ) (hz : z ∈ closedBall (x:ℂ) (x/2)) : z ≠ 0 := by
      have h := shellGlue_inv_re_lower x hx z hz
      intro hz0
      simp [hz0] at h
      have : 0 < 2 / (9*x) := by positivity
      linarith
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ((differentiableAt_id.inv (hne z (ball_subset_closedBall hz))).neg.cexp).differentiableWithinAt
    · intro z hz
      exact ((continuousAt_id.inv₀ (hne z (closure_ball_subset_closedBall hz))).neg.cexp).continuousWithinAt
  · intro z hz
    rw [Complex.norm_exp, Complex.neg_re]
    apply Real.exp_le_exp.mpr
    linarith [shellGlue_inv_re_lower x hx z (sphere_subset_closedBall hz)]

/-- The Cauchy bound has the required factorial-square growth uniformly
as the center approaches the flat gluing point. -/
theorem shellGlue_complex_iteratedDeriv_gevrey_bound (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖iteratedDeriv n (fun z : ℂ => Complex.exp (-z⁻¹)) (x : ℂ)‖ ≤
      9 ^ n * (n.factorial : ℝ)^2 := by
  apply (shellGlue_complex_iteratedDeriv_bound x hx n).trans
  have h := shellGlue_pow_mul_exp_neg_le (2/(9*x)) (by positivity) n
  have he : (n.factorial : ℝ) * Real.exp (-(2/(9*x))) / (x/2)^n =
      ((n.factorial : ℝ) * 9^n) * ((2/(9*x))^n * Real.exp (-(2/(9*x)))) := by
    simp only [div_pow, mul_pow]
    field_simp [hx.ne']
    <;> ring
  rw [he]
  calc
    _ ≤ ((n.factorial : ℝ) * 9^n) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Restricting a holomorphic function to the real line commutes with
all iterated derivatives, locally on an open holomorphic domain. -/
theorem shellGlue_real_restriction_iteratedDeriv (f : ℂ → ℂ) (s : Set ℂ)
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (n : ℕ) (x : ℝ)
    (hx : (x : ℂ) ∈ s) :
    iteratedDeriv n (fun y : ℝ => (f y).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have han : AnalyticOnNhd ℂ (iteratedDeriv n f) s := by
      rw [iteratedDeriv_eq_iterate]
      exact hf.iterated_deriv n
    have hd := (han (x:ℂ) hx).differentiableAt.hasDerivAt.real_of_complex
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    change deriv (iteratedDeriv n (fun y : ℝ => (f y).re)) x = _
    rw [← hd.deriv]
    apply Filter.EventuallyEq.deriv_eq
    have hnear : ∀ᶠ y : ℝ in nhds x, (y : ℂ) ∈ s :=
      (Complex.continuous_ofReal.continuousAt).preimage_mem_nhds (hs.mem_nhds hx)
    filter_upwards [hnear] with y hy
    exact ih y hy

/-- Positive-center derivatives of the flat real exponential inherit the
holomorphic estimate. -/
theorem shellGlue_iteratedDeriv_bound_pos (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖iteratedDeriv n expNegInvGlue x‖ ≤ 9^n * (n.factorial : ℝ)^2 := by
  let f : ℂ → ℂ := fun z => Complex.exp (-z⁻¹)
  have he : expNegInvGlue =ᶠ[nhds x] (fun y : ℝ => (f y).re) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [f, expNegInvGlue, hy.not_ge, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]
  rw [he.iteratedDeriv_eq n]
  have hanalytic : AnalyticOnNhd ℂ f ({0}ᶜ : Set ℂ) := by
    intro z hz
    have hz0 : z ≠ 0 := by simpa using hz
    exact ((analyticAt_id.inv hz0).neg).cexp
  rw [shellGlue_real_restriction_iteratedDeriv f {0}ᶜ isOpen_compl_singleton
    hanalytic n x (by simpa using (Complex.ofReal_ne_zero.mpr hx.ne'))]
  have hnorm : ‖(iteratedDeriv n f (x : ℂ)).re‖ ≤ ‖iteratedDeriv n f (x : ℂ)‖ := by
    simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm _
  exact hnorm.trans (shellGlue_complex_iteratedDeriv_gevrey_bound x hx n)

/-- At and to the left of the flat gluing point every derivative is zero. -/
theorem shellGlue_iteratedDeriv_eq_zero (x : ℝ) (hx : x ≤ 0) (n : ℕ) :
    iteratedDeriv n expNegInvGlue x = 0 := by
  have hneg (y : ℝ) (hy : y < 0) : iteratedDeriv n expNegInvGlue y = 0 := by
    have he : expNegInvGlue =ᶠ[nhds y] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hy] with z hz
      exact expNegInvGlue.zero_of_nonpos hz.le
    rw [he.iteratedDeriv_eq n]
    cases n <;> simp
  rcases hx.lt_or_eq with hx | rfl
  · exact hneg x hx
  · have hc : Continuous (iteratedDeriv n expNegInvGlue) :=
      (expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).continuous_iteratedDeriv n (by simp)
    have hs : IsClosed {y : ℝ | iteratedDeriv n expNegInvGlue y = 0} :=
      isClosed_eq hc continuous_const
    have hsub : Iio (0 : ℝ) ⊆ {y : ℝ | iteratedDeriv n expNegInvGlue y = 0} := hneg
    exact (closure_minimal hsub hs) (by simp)

/-- Global factorial-square bounds for the actual smooth flat function. -/
theorem shellGlue_iteratedDeriv_gevrey_bound (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n expNegInvGlue x‖ ≤ 9^n * (n.factorial : ℝ)^2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [shellGlue_iteratedDeriv_eq_zero x hx n, norm_zero]
    positivity
  · exact shellGlue_iteratedDeriv_bound_pos x hx n

end TiltedIsing.Impl.RG
