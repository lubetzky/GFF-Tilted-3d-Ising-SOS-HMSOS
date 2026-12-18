-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Top-shell quartic coefficient in momentum variables

The four `π` translates arise from selecting the parity class of the
horizontal or vertical line. Their top-cutoff sum is one on the
central support. The inner cutoff contributes the complement of the
sum of the four shell translates. This gives a nonnegative form of
the proposed second-order increment integral.

This module proves the integral inequality. Identifying this expression
with the expansion of the grouped plane trajectory requires the signed
Wick reindexing and small-coupling remainder estimates.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG Filter MeasureTheory
open scoped Topology

/-- Sum of the four shifted inner cutoffs on the top support.
Absolute coordinates and their complements represent the shifts
by half a reciprocal-lattice period. -/
noncomputable def topInnerAlias (p : ℝ × ℝ) : ℝ :=
  cutoffLift 1 (|p.1|, |p.2|) +
    cutoffLift 1 (Real.pi - |p.1|, |p.2|) +
    cutoffLift 1 (|p.1|, Real.pi - |p.2|) +
    cutoffLift 1 (Real.pi - |p.1|, Real.pi - |p.2|)

private theorem topFactor_bounds (x : ℝ) :
    0 ≤ topFactor x ∧ topFactor x ≤ 1 := by
  unfold topFactor theta
  have h₁ := cdf_range ((x + Real.pi / 2) / width)
  have h₂ := cdf_range ((-x + Real.pi / 2) / width)
  exact ⟨mul_nonneg h₁.1 h₂.1,
    (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by simpa using h₂.2)⟩

private theorem topFactor_one {x : ℝ} (hx : |x| ≤ Real.pi / 3) : topFactor x = 1 := by
  have h := (theta_one_iff width_pos width_le_half_pi (abs_nonneg x)).2
    (by unfold width; linarith)
  change topFactor |x| = 1 at h
  rcases le_or_gt 0 x with hx' | hx'
  · simpa only [abs_of_nonneg hx'] using h
  · simpa only [abs_of_neg hx', topFactor_even] using h

private theorem topLift_one {p : ℝ × ℝ} (hp : momentumNorm p ≤ Real.pi / 3) :
    cutoffLift 0 p = 1 := by
  rw [cutoffLift, topLift, topFactor_one ((coord_le_momentumNorm p).1.trans hp),
    topFactor_one ((coord_le_momentumNorm p).2.trans hp), one_mul]

private theorem firstInner_zero {p : ℝ × ℝ} (hp : Real.pi / 3 ≤ momentumNorm p) :
    cutoffLift 1 p = 0 := by
  apply theta_zero width_pos width_le_half_pi
  unfold width
  change Real.pi / 2 + Real.pi / 6 ≤ (2 : ℝ) ^ 1 * momentumNorm p
  linarith

private theorem firstInner_one {p : ℝ × ℝ} (hp : momentumNorm p ≤ Real.pi / 6) :
    cutoffLift 1 p = 1 := by
  apply (theta_one_iff width_pos width_le_half_pi
    (mul_nonneg (by positivity) (momentumNorm_nonneg p))).2
  unfold width
  change (2 : ℝ) ^ 1 * momentumNorm p ≤ Real.pi / 2 - Real.pi / 6
  linarith

theorem topShellLift_nonneg (p : ℝ × ℝ) : 0 ≤ shellLift 0 p := by
  rw [shellLift, sub_nonneg]
  rcases le_or_gt (momentumNorm p) (Real.pi / 3) with hp | hp
  · rw [topLift_one hp]
    exact (cutoff_range 1 p).2
  · rw [firstInner_zero hp.le, cutoffLift, topLift]
    exact mul_nonneg (topFactor_bounds p.1).1 (topFactor_bounds p.2).1

theorem topInnerAlias_nonneg (p : ℝ × ℝ) : 0 ≤ topInnerAlias p := by
  unfold topInnerAlias
  exact add_nonneg
    (add_nonneg (add_nonneg (cutoff_range 1 _).1 (cutoff_range 1 _).1)
      (cutoff_range 1 _).1)
    (cutoff_range 1 _).1

/-- The two top factors at reciprocal half-period translates add to
one in the folded coordinate. -/
theorem topFactor_folded_add {x : ℝ} (hx : |x| ≤ Real.pi) :
    topFactor |x| + topFactor (Real.pi - |x|) = 1 := by
  have ht : abs (|x| - Real.pi / 2) ≤ Real.pi / 2 := by
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg x]
  unfold topFactor
  convert theta_reflect width_pos width_le_half_pi ht using 2 <;> ring

/-- On the central square, the sum of the four folded translates of
the shell lift is the complement of the shifted inner cutoff mass. -/
theorem topShellLift_folded_sum (p : ℝ × ℝ) (hx : |p.1| ≤ Real.pi) (hy : |p.2| ≤ Real.pi) :
    shellLift 0 (|p.1|, |p.2|) +
      shellLift 0 (Real.pi - |p.1|, |p.2|) +
      shellLift 0 (|p.1|, Real.pi - |p.2|) +
      shellLift 0 (Real.pi - |p.1|, Real.pi - |p.2|) =
      1 - topInnerAlias p := by
  simp only [shellLift, cutoffLift, topLift, topInnerAlias]
  have h :=
    congrArg₂ (· * ·) (topFactor_folded_add hx) (topFactor_folded_add hy)
  linarith [show
      topFactor |p.1| * topFactor |p.2| +
        topFactor (Real.pi - |p.1|) * topFactor |p.2| +
        topFactor |p.1| * topFactor (Real.pi - |p.2|) +
        topFactor (Real.pi - |p.1|) * topFactor (Real.pi - |p.2|) = 1 by
    rw [← one_mul (1 : ℝ), ← h]
    ring]

private theorem topShellLift_zero_of_axis {p : ℝ × ℝ}
    (hp : 2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2|) :
    shellLift 0 p = 0 := by
  have hn := hp.elim (fun h => h.trans (coord_le_momentumNorm p).1)
    (fun h => h.trans (coord_le_momentumNorm p).2)
  have hπ : Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  rw [shellLift, firstInner_zero (hπ.trans hn), sub_zero, cutoffLift, topLift]
  rcases hp with hp | hp <;> simp [topFactor_zero hp]

private theorem topShellLift_hasCompactSupport : HasCompactSupport (shellLift 0) := by
  let c := 2 * Real.pi / 3
  let K := (Set.Icc (-c) c).prod (Set.Icc (-c) c)
  have h : Function.support (shellLift 0) ⊆ K := by
    intro p hp
    exact ⟨abs_le.mp (le_of_not_ge fun h => hp (topShellLift_zero_of_axis (Or.inl h))),
      abs_le.mp (le_of_not_ge fun h => hp (topShellLift_zero_of_axis (Or.inr h)))⟩
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact K).of_isClosed_subset isClosed_closure
    (closure_minimal h (isClosed_Icc.prod isClosed_Icc))

private theorem topShellLift_eventually_zero_of_sine_zero (p : ℝ × ℝ)
    (hp : Real.sin p.1 = 0 ∧ Real.sin p.2 = 0) :
    shellLift 0 =ᶠ[𝓝 p] (fun _ => 0) := by
  by_cases h : |p.1| ≤ 2 * Real.pi / 3 ∧ |p.2| ≤ 2 * Real.pi / 3
  · have hπ : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    have h₁ := abs_lt.mp (h.1.trans_lt hπ)
    have h₂ := abs_lt.mp (h.2.trans_lt hπ)
    have hz : p = 0 := Prod.ext
      ((Real.sin_eq_zero_iff_of_lt_of_lt h₁.1 h₁.2).mp hp.1)
      ((Real.sin_eq_zero_iff_of_lt_of_lt h₂.1 h₂.2).mp hp.2)
    subst p
    have hopen : IsOpen {q : ℝ × ℝ | momentumNorm q < Real.pi / 6} :=
      isOpen_lt (by unfold momentumNorm; fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds
      (by simpa [momentumNorm] using (show 0 < Real.pi / 6 by positivity) :
        (0 : ℝ × ℝ) ∈ {q | momentumNorm q < Real.pi / 6})] with q hq
    change momentumNorm q < Real.pi / 6 at hq
    rw [shellLift, topLift_one (hq.le.trans (by linarith [Real.pi_pos])),
      firstInner_one hq.le, sub_self]
  · push Not at h
    by_cases h₁ : |p.1| ≤ 2 * Real.pi / 3
    · filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds
        (h h₁)] with q hq using topShellLift_zero_of_axis (Or.inr hq.le)
    · filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds
        (lt_of_not_ge h₁)] with q hq using topShellLift_zero_of_axis (Or.inl hq.le)

/-- The top shell vanishes at every zero of the massless denominator. -/
theorem topShellLift_zero_of_sine_zero (p : ℝ × ℝ)
    (hp : Real.sin p.1 = 0 ∧ Real.sin p.2 = 0) : shellLift 0 p = 0 :=
  (topShellLift_eventually_zero_of_sine_zero p hp).eq_of_nhds

/-- The integrand of the order-two test, with the positive factor
`1 / (4 * (2 * π)^2)` kept outside the integral. -/
noncomputable def planeTopIncrementDensity (p : ℝ × ℝ) : ℝ :=
  let A := Real.sin p.1 ^ 2
  let B := Real.sin p.2 ^ 2
  shellLift 0 p * ((2 * A * B + topInnerAlias p *
    (A ^ 2 * (1 - B) + B ^ 2 * (1 - A))) / (A + B) ^ 2)

/-- The scalar top-shell test for the second-order normalized increment. -/
noncomputable def planeTopIncrementIntegral : ℝ :=
  (∫ p : ℝ × ℝ, planeTopIncrementDensity p) / (4 * (2 * Real.pi) ^ 2)

/-- The three contributions to the momentum density are the outgoing
field divisor, the length-three contour, and the symmetrized
two-plaquette term. This identity isolates the algebra of passing from
their signed expression to the positive form. -/
theorem planeTopIncrementDensity_eq_signed (p : ℝ × ℝ) :
    let A := Real.sin p.1 ^ 2
    let B := Real.sin p.2 ^ 2
    planeTopIncrementDensity p =
      shellLift 0 p * (1 - (A * B) / (A + B) -
        (1 - topInnerAlias p) * (A ^ 2 * (1 - B) + B ^ 2 * (1 - A)) /
          (A + B) ^ 2) := by
  dsimp only [planeTopIncrementDensity]
  by_cases h : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 = 0
  · have hz : Real.sin p.1 = 0 ∧ Real.sin p.2 = 0 :=
      ⟨by nlinarith [sq_nonneg (Real.sin p.2)],
        by nlinarith [sq_nonneg (Real.sin p.1)]⟩
    have hf := (topShellLift_eventually_zero_of_sine_zero p hz).eq_of_nhds
    simp [show shellLift 0 p = 0 from hf]
  · field_simp [h]
    ring

theorem planeTopIncrementDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ planeTopIncrementDensity p := by
  have h₁ : Real.sin p.1 ^ 2 ≤ 1 :=
    (sq_le_sq.mpr (by simpa using abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ :
      |Real.sin p.1| ≤ |(1 : ℝ)|)).trans_eq (by norm_num)
  have h₂ : Real.sin p.2 ^ 2 ≤ 1 :=
    (sq_le_sq.mpr (by simpa using abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ :
      |Real.sin p.2| ≤ |(1 : ℝ)|)).trans_eq (by norm_num)
  unfold planeTopIncrementDensity
  exact mul_nonneg (topShellLift_nonneg p) (div_nonneg
    (add_nonneg (by positivity)
      (mul_nonneg (topInnerAlias_nonneg p)
        (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₂))
          (mul_nonneg (by positivity) (sub_nonneg.mpr h₁))))) (by positivity))

theorem planeTopIncrementDensity_continuous : Continuous planeTopIncrementDensity := by
  have hc (j : ℕ) : Continuous (cutoffLift j) := (cutoffLift_gevrey j).1.continuous
  have hf : Continuous (shellLift 0) := (hc 0).sub (hc 1)
  have ha : Continuous topInnerAlias := by
    unfold topInnerAlias
    exact (((hc 1).comp (continuous_fst.abs.prodMk continuous_snd.abs)).add
      ((hc 1).comp ((continuous_const.sub continuous_fst.abs).prodMk continuous_snd.abs))).add
        (((hc 1).comp (continuous_fst.abs.prodMk (continuous_const.sub continuous_snd.abs))))
      |>.add ((hc 1).comp ((continuous_const.sub continuous_fst.abs).prodMk
        (continuous_const.sub continuous_snd.abs)))
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hz : Real.sin p.1 = 0 ∧ Real.sin p.2 = 0
  · have hconst : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) p := continuousAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [topShellLift_eventually_zero_of_sine_zero p hz] with q hq
    simp [planeTopIncrementDensity, show shellLift 0 q = 0 from hq]
  · have hd : (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2) ^ 2 ≠ 0 := by
      intro h
      have he : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 = 0 := by nlinarith
      exact hz ⟨by nlinarith [sq_nonneg (Real.sin p.2)],
        by nlinarith [sq_nonneg (Real.sin p.1)]⟩
    unfold planeTopIncrementDensity
    refine hf.continuousAt.mul (ContinuousAt.div ?_ ?_ hd)
    · fun_prop
    · fun_prop

theorem planeTopIncrementDensity_integrable : Integrable planeTopIncrementDensity := by
  apply planeTopIncrementDensity_continuous.integrable_of_hasCompactSupport
  apply topShellLift_hasCompactSupport.mono
  intro p hp hz
  exact hp (by simp [planeTopIncrementDensity, show shellLift 0 p = 0 from hz])

/-- The top-shell increment integral is strictly positive. The first
nonnegative summand is already positive in a neighborhood of
`(π/3, π/3)` where the top cutoff is one and the inner cutoff is zero. -/
theorem planeTopIncrementIntegral_pos : 0 < planeTopIncrementIntegral := by
  let p : ℝ × ℝ := (Real.pi / 3, Real.pi / 3)
  have hp : shellLift 0 p = 1 := by
    have hrad : Real.pi / 3 ≤ momentumNorm p := by
      simpa [p, abs_of_pos (show 0 < Real.pi / 3 by positivity)] using
        (coord_le_momentumNorm p).1
    have ht : topFactor (Real.pi / 3) = 1 :=
      topFactor_one (by rw [abs_of_pos (show 0 < Real.pi / 3 by positivity)])
    rw [shellLift, firstInner_zero hrad, sub_zero, cutoffLift, topLift]
    simp [p, ht]
  have hs : Real.sin (Real.pi / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hb : 0 ≤ 1 - Real.sin (Real.pi / 3) ^ 2 := by
    rw [Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  have hn : 0 < planeTopIncrementDensity p := by
    unfold planeTopIncrementDensity
    rw [hp, one_mul]
    dsimp only [p]
    exact div_pos
      (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (topInnerAlias_nonneg _)
        (add_nonneg (mul_nonneg (by positivity) hb) (mul_nonneg (by positivity) hb))))
      (by positivity)
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero
    planeTopIncrementDensity_continuous planeTopIncrementDensity_integrable
    planeTopIncrementDensity_nonneg hn.ne') (by positivity)

end TiltedIsing.Impl.Reference.GMT17Native
