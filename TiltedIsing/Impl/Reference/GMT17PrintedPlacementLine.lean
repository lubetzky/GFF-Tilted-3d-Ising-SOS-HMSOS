-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
public import TiltedIsing.Impl.Reference.GMT17NativePlaneImages
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Polynomial moments of the guarded printed line

The incoming ratio is real. The two printed guards suffice for smoothness
of the central multiplier and fixed-scale decay of every polynomial order.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell Filter Topology
open scoped ContDiff

private theorem contDiff_sineDirac (c : Fin 4) :
    ContDiff ℝ ∞ (fun p : Momentum => 2 * dirac (plusChirality c) (sineMomentum p)) := by
  let w : ℂ := if plusChirality c then 1 else -1
  have he : (fun p : Momentum => 2 * dirac (plusChirality c) (sineMomentum p)) =
      fun p : Momentum => 2 * (-Complex.I * (Real.sin p.1 : ℂ) + w * (Real.sin p.2 : ℂ)) := by
    funext p
    cases hc : plusChirality c <;> apply Complex.ext <;>
      simp [dirac, sineMomentum, w, hc, Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
  rw [he]
  have h₁ : ContDiff ℝ ∞ (fun p : Momentum => (Real.sin p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)
  have h₂ : ContDiff ℝ ∞ (fun p : Momentum => (Real.sin p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)
  exact contDiff_const.mul ((contDiff_const.mul h₁).add (contDiff_const.mul h₂))

/-- On the guarded real domain of (6.43)–(6.45), pp. 52–53, the
central multiplier is smooth across both the sine zeros and the seam. -/
theorem covarianceLift_contDiff_of_dressingDefined {j : ℕ} {z : ℝ}
    (h : dressingDefined j z) (hz : 1 + z ≠ 0) (c : Fin 4) :
    ContDiff ℝ ∞ (covarianceLift j (z : ℂ) c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    exact contDiffAt_const.congr_of_eventuallyEq (covarianceLift_eventually_zero_at_origin j z c)
  by_cases ho : |p.1| ≤ 2 * Real.pi / 3 ∧ |p.2| ≤ 2 * Real.pi / 3
  · have hπ : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    have hD := sine_denominator_ne (ho.1.trans_lt hπ) (ho.2.trans_lt hπ) hp c
    have hd : 1 + (z : ℂ) * (cutoffLift j p : ℂ) ≠ 0 := by
      exact_mod_cast (dressedDenominator_pos_of_positive_divisor (j := j)
        (dressingDefined_pos_of_divisor_ne_zero h hz) p).ne'
    have hχ (k : ℕ) : ContDiff ℝ ∞ (fun q => (cutoffLift k q : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (cutoffLift_gevrey k).1
    have hf : ContDiff ℝ ∞ (fun q => (shellLift j q : ℂ)) := by
      simpa only [shellLift, Complex.ofReal_sub] using (hχ j).sub (hχ (j + 1))
    have hDen : ContDiffAt ℝ ∞ (fun q => 1 + (z : ℂ) * (cutoffLift j q : ℂ)) p :=
      contDiffAt_const.add (contDiffAt_const.mul (hχ j).contDiffAt)
    unfold covarianceLift
    simpa only [div_eq_mul_inv] using
      (((hf.contDiffAt.mul contDiffAt_const).mul (hDen.fun_inv hd)).mul
        ((contDiff_sineDirac c).contDiffAt.fun_inv hD))
  · have hv : ∀ᶠ q : Momentum in 𝓝 p, 2 * Real.pi / 3 ≤ |q.1| ∨ 2 * Real.pi / 3 ≤ |q.2| := by
      push Not at ho
      by_cases h₁ : |p.1| ≤ 2 * Real.pi / 3
      · filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds (ho h₁)]
          with q hq using Or.inr hq.le
      · filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds (lt_of_not_ge h₁)]
          with q hq using Or.inl hq.le
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hv] with q hq using covarianceLift_zero_of_axis j z c hq

/-- At a fixed guarded shell, the line of (6.43), p. 52, has bounded
norm with any polynomial weight in the lattice displacement. -/
theorem dressedLine_power_bound_of_dressingDefined {j : ℕ} {z : ℝ}
    (h : dressingDefined j z) (hz : 1 + z ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Leg,
      ‖dressedLine j z x y‖ * (1 + ‖realPosition (x.1 - y.1)‖) ^ m ≤ C := by
  classical
  choose C hC hbound using fun c : Fin 4 =>
    planar_decay_pow_of_contDiff (covarianceLift_contDiff_of_dressingDefined h hz c)
      (covarianceLift_hasCompactSupport j (z : ℂ) c) m
  refine ⟨∑ c, C c, Finset.sum_nonneg (fun c _ => hC c), fun x y => ?_⟩
  by_cases hc : x.2 = y.2
  · let u := -realPosition (x.1 - y.1)
    have hu : (1 + ‖realPosition (x.1 - y.1)‖) ^ m ≤
        (1 + |u.1|) ^ m * (1 + |u.2|) ^ m := by
      rw [← norm_neg (realPosition (x.1 - y.1))]
      change (1 + ‖u‖) ^ m ≤ _
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total |u.1| |u.2| with h₁ | h₂
      · rw [max_eq_right h₁]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg u.1)) (n := m))
          (show 0 ≤ (1 + |u.2|) ^ m by positivity)
      · rw [max_eq_left h₂]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg u.2)) (n := m))
          (show 0 ≤ (1 + |u.1|) ^ m by positivity)
    rw [dressedLine, planeCovariance_eq_interpolation _ _ _ _ hc]
    exact ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (hbound x.2 u)).trans
      (Finset.single_le_sum (fun c _ => hC c) (Finset.mem_univ x.2))
  · simpa [dressedLine, planeCovariance, hc] using Finset.sum_nonneg (fun c _ => hC c)

end TiltedIsing.Impl.Reference.GMT17Printed
