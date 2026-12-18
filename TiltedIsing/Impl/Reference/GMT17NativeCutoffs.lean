-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
public import TiltedIsing.External.Defs.GMT17NativeTopFactor
public import TiltedIsing.External.Defs.GMT17NativeTopLift
public import TiltedIsing.External.Defs.GMT17NativeCutoffLift
public import TiltedIsing.External.Defs.GMT17NativeShellLift
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-! # GMT17 top and inner cutoffs

Appendix C, (C.2)–(C.3), and (2.35)–(2.36). The shared width is π/6.
The top is a product on the momentum torus. For inner scales, dilate the
central radial lift before summing its translates. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell Set TiltedIsing.Impl.RG

/-- The periodization of the one-coordinate top factor in (C.2). -/
noncomputable def torusTopFactor (x : ℝ) : ℝ :=
  ∑' n : ℤ, topFactor (x + 2 * Real.pi * (n : ℝ))

/-- The torus product top of (C.2). -/
noncomputable def torusTop (p : ℝ × ℝ) : ℝ := torusTopFactor p.1 * torusTopFactor p.2

/-- The torus shift in (C.3). -/
noncomputable def momentumShift (n : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi * (n.1 : ℝ), 2 * Real.pi * (n.2 : ℝ))

/-- Periodization of the dilated central radial cutoff for the inner scales. -/
noncomputable def torusInner (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℤ × ℤ, GMT17NativeShell.cutoff j (p + momentumShift n)

/-- Periodic cutoff of (2.35), with the product top at h = 0. -/
noncomputable def cutoff : ℕ → (ℝ × ℝ) → ℝ
  | 0 => torusTop
  | j + 1 => torusInner (j + 1)

/-- Torus shell multiplier in (2.35)–(2.36). -/
noncomputable def shell (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  cutoff j p - cutoff (j + 1) p

theorem topFactor_even (x : ℝ) : topFactor (-x) = topFactor x := by
  simp only [topFactor, theta, neg_neg, mul_comm]

theorem topFactor_zero {x : ℝ} (hx : 2 * Real.pi / 3 ≤ |x|) : topFactor x = 0 := by
  have h : topFactor |x| = topFactor x := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, topFactor_even]
  rw [← h]
  exact theta_zero width_pos width_le_half_pi (by unfold width; linarith)

private theorem large_translate {x : ℝ} (hx : |x| < 7 * Real.pi / 6)
    {n : ℤ} (hn : n ≠ 0) : 2 * Real.pi / 3 ≤ |x + 2 * Real.pi * (n : ℝ)| := by
  have hp : 0 < 2 * Real.pi := by positivity
  obtain h | h : n ≤ -1 ∨ 1 ≤ n := by omega
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' hp.le
    exact le_trans (by linarith [(abs_lt.mp hx).2]) (neg_le_abs _)
  · have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' hp.le
    exact le_trans (by linarith [(abs_lt.mp hx).1]) (le_abs_self _)

theorem torusTopFactor_eq_topFactor {x : ℝ} (hx : |x| < 7 * Real.pi / 6) :
    torusTopFactor x = topFactor x := by
  unfold torusTopFactor
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    exact topFactor_zero (large_translate hx hn)

theorem coord_le_momentumNorm (p : ℝ × ℝ) :
    |p.1| ≤ momentumNorm p ∧ |p.2| ≤ momentumNorm p := by
  rw [← Real.sqrt_sq_eq_abs p.1, ← Real.sqrt_sq_eq_abs p.2]
  exact ⟨Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2]),
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1])⟩

theorem torusInner_eq_central (j : ℕ) {p : ℝ × ℝ}
    (h₁ : |p.1| < 7 * Real.pi / 6) (h₂ : |p.2| < 7 * Real.pi / 6) :
    torusInner j p = GMT17NativeShell.cutoff j p := by
  unfold torusInner
  rw [tsum_eq_single (0 : ℤ × ℤ)]
  · have hzero : momentumShift 0 = 0 := by ext <;> simp [momentumShift]
    rw [hzero, add_zero]
  · intro n hn
    have hnorm : 2 * Real.pi / 3 ≤ momentumNorm (p + momentumShift n) := by
      rcases eq_or_ne n.1 0 with h | h
      · have hn₂ : n.2 ≠ 0 := fun h' => hn (Prod.ext h h')
        exact (large_translate h₂ hn₂).trans (coord_le_momentumNorm (p + momentumShift n)).2
      · exact (large_translate h₁ h).trans (coord_le_momentumNorm (p + momentumShift n)).1
    have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    apply theta_zero width_pos width_le_half_pi
    unfold width
    have hmul := mul_le_mul_of_nonneg_right hpow (momentumNorm_nonneg (p + momentumShift n))
    linarith

theorem cutoff_eq_cutoffLift (j : ℕ) {p : ℝ × ℝ}
    (h₁ : |p.1| < 7 * Real.pi / 6) (h₂ : |p.2| < 7 * Real.pi / 6) :
    cutoff j p = cutoffLift j p := by
  cases j with
  | zero => simp [cutoff, cutoffLift, torusTop, topLift,
      torusTopFactor_eq_topFactor h₁, torusTopFactor_eq_topFactor h₂]
  | succ j => exact torusInner_eq_central (j + 1) h₁ h₂

theorem shell_eq_shellLift (j : ℕ) {p : ℝ × ℝ}
    (h₁ : |p.1| < 7 * Real.pi / 6) (h₂ : |p.2| < 7 * Real.pi / 6) :
    shell j p = shellLift j p := by
  simp only [shell, shellLift, cutoff_eq_cutoffLift _ h₁ h₂]

private theorem momentumShift_add (m n : ℤ × ℤ) :
    momentumShift (m + n) = momentumShift m + momentumShift n := by
  ext <;> simp [momentumShift, mul_add]

theorem torusInner_periodic (j : ℕ) (p : ℝ × ℝ) (n : ℤ × ℤ) :
    torusInner j (p + momentumShift n) = torusInner j p := by
  unfold torusInner
  convert (Equiv.addLeft n).tsum_eq
    (fun m => GMT17NativeShell.cutoff j (p + momentumShift m)) using 2
  funext m
  change _ = GMT17NativeShell.cutoff j (p + momentumShift (n + m))
  rw [momentumShift_add, add_assoc]

theorem cutoff_periodic (j : ℕ) (p : ℝ × ℝ) (n : ℤ × ℤ) :
    cutoff j (p + momentumShift n) = cutoff j p := by
  cases j with
  | zero =>
    have h (x : ℝ) (k : ℤ) : torusTopFactor (x + 2 * Real.pi * (k : ℝ)) =
        torusTopFactor x := by
      unfold torusTopFactor
      convert (Equiv.addLeft k).tsum_eq (fun m : ℤ => topFactor (x + 2 * Real.pi * (m : ℝ))) using 2
      funext m
      change _ = topFactor (x + 2 * Real.pi * ((k + m : ℤ) : ℝ))
      congr 1
      push_cast
      ring
    exact congrArg₂ (· * ·) (h p.1 n.1) (h p.2 n.2)
  | succ j => exact torusInner_periodic (j + 1) p n

theorem torusInner_zero_eq (p : ℝ × ℝ) : torusInner 0 p = torusCutoff width p := by
  simp only [torusInner, torusCutoff, profile, GMT17NativeShell.cutoff, pow_zero, one_mul,
    momentumShift]

/-- The first inner cutoff vanishes at the edge of the central momentum cell.
Doubling a torus representative before evaluating (C.3) would return one. -/
theorem inner_one_pi :
    cutoff 1 (Real.pi, 0) = 0 ∧ torusCutoff width (2 * Real.pi, 0) = 1 := by
  constructor
  · rw [cutoff_eq_cutoffLift 1 (p := (Real.pi, 0))
      (by simp only [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]) (by simp [Real.pi_pos]),
      cutoffLift, GMT17NativeShell.cutoff]
    apply theta_zero width_pos width_le_half_pi
    simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos, width]
    linarith [Real.pi_pos]
  · rw [← torusInner_zero_eq]
    have hp : ((2 * Real.pi, 0) : ℝ × ℝ) = (0 : ℝ × ℝ) + momentumShift (1, 0) := by
      ext <;> simp [momentumShift]
    rw [hp, torusInner_periodic, torusInner_eq_central 0 (by simp [Real.pi_pos])
      (by simp [Real.pi_pos])]
    simpa [GMT17NativeShell.cutoff, momentumNorm] using
      (theta_one_iff width_pos width_le_half_pi (x := 0) le_rfl).mpr
        (by unfold width; linarith [Real.pi_pos])

end TiltedIsing.Impl.Reference.GMT17Native
