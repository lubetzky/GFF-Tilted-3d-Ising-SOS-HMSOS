-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationSquareFourier
import Mathlib.Tactic

/-! # Gevrey moments imply lattice decay

This numerical optimization applies to lattice frequencies, so no
continuation of an integer-frequency moment estimate to real
frequencies is assumed.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The factorial-square moment optimization at a single frequency. -/
theorem firstIntegration_gevrey_decay_at (z : ℂ) (t A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hm : ∀ n : ℕ, |t|^n*‖z‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2) :
    ‖z‖ ≤ 4*A*Real.exp (-(Real.log 4/4)*Real.sqrt (|t|/B)) := by
  have hh : ∀ u : ℝ, ∀ n : ℕ, |u|^n*‖if u=t then z else (0 : ℂ)‖ ≤
      A*B^n*(Nat.factorial n : ℝ)^2 := by
    intro u n
    by_cases hu : u=t
    · subst u
      simpa using hm n
    · simp only [if_neg hu,norm_zero,mul_zero]
      positivity
  simpa only [ite_true] using
    gevreyTwo_moment_bound_decay (fun u => if u=t then z else 0) A B hA hB hh t

/-- Two coordinate moment bounds imply stretched-exponential decay in
the source Euclidean norm. Constants precede all lattice displacements. -/
theorem firstIntegration_lattice_decay_of_moments (f : ℤ × ℤ → ℂ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : ∀ x n, |(x.1 : ℝ)|^n*‖f x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2)
    (hy : ∀ x n, |(x.2 : ℝ)|^n*‖f x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℤ × ℤ,
      ‖f x‖ ≤ C*Real.exp (-c*Real.sqrt (momentumNorm (x.1,x.2))) := by
  let c := (Real.log 4/4)/Real.sqrt (Real.sqrt 2*B)
  have hlog : 0 < Real.log 4/4 := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨4*A,c,by positivity,hc,?_⟩
  intro x
  let t := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hm (n : ℕ) : |t|^n*‖f x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2 := by
    rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
    · simpa only [t,max_eq_right h,abs_abs] using hy x n
    · simpa only [t,max_eq_left h,abs_abs] using hx x n
  have hb := firstIntegration_gevrey_decay_at (f x) t A B hA hB hm
  rw [abs_of_nonneg ht] at hb
  have hn : momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) ≤ Real.sqrt 2*t := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using
      momentumNorm_le_sqrt_two_mul_productNorm ((x.1 : ℝ),(x.2 : ℝ))
  have hs : Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ))/(Real.sqrt 2*B)) ≤ Real.sqrt (t/B) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt 2*B) hB).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn hB.le]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*A)
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_div (momentumNorm_nonneg _)] at hs
  dsimp [c]
  convert neg_le_neg (mul_le_mul_of_nonneg_left hs hlog.le) using 1 <;> ring

end TiltedIsing.Impl.RG
