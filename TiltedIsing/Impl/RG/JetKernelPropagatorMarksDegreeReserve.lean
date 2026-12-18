-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksBBF
public import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import Mathlib.Tactic

/-! # Degree reserve for individual propagator marks, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`] -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- At total field degree (N), the choices of a tree line or residual
matrix entry cost at most (N^2). A strict exponential reserve pays
for these choices uniformly in (N). -/
theorem jetPropagatorMark_degreeReserve (N lines residual : ℕ)
    (h : lines + residual ≤ N) :
    ((lines : ℝ) + (residual : ℝ) ^ 2) * (4 / 5 : ℝ) ^ N ≤ 250 := by
  have hn : (N : ℝ) ^ 2 ≤ 2 * ((N + 2).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hm : (lines : ℝ) + (residual : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have h' : (lines : ℝ) + (residual : ℝ) ≤ N := by exact_mod_cast h
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (lines : ℝ) + residual) h' 2
    cases lines with
    | zero => simpa using hp
    | succ l =>
      push_cast at hp ⊢
      nlinarith [show 0 ≤ (l : ℝ) * residual by positivity,
        show 0 ≤ (l : ℝ) ^ 2 by positivity]
  have hc := hm.trans hn
  calc
    _ ≤ (2 * ((N + 2).choose 2 : ℝ)) * (4 / 5 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2 * (((N + 2).choose 2 : ℝ) * (4 / 5 : ℝ) ^ N) := by ring
    _ ≤ _ := by linarith [jetKernelOneStep_self_sequence_bound N]

/-- Sum a positive individual-mark bound after reserving one factor
((4/5)^{N}) in each unmarked datum. The envelope can be the mass of a
countable spatial, degree and subtree index. -/
theorem jetPropagatorMark_tsum_le_of_degreeReserve
    {I : Type*} (degree lines residual : I → ℕ) (mark envelope : I → ℝ≥0∞)
    (d : ℝ) (hd : 0 ≤ d)
    (hdegree : ∀ i, lines i + residual i ≤ degree i)
    (hmark : ∀ i, mark i ≤ ENNReal.ofReal (d *
      (((lines i : ℝ) + (residual i : ℝ) ^ 2) * (4 / 5 : ℝ) ^ degree i)) * envelope i) :
    (∑' i, mark i) ≤ ENNReal.ofReal (250 * d) * ∑' i, envelope i := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => (hmark i).trans ?_
  refine mul_le_mul_left ?_ (envelope i)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (250 : ℝ) d]
  exact mul_le_mul_of_nonneg_left (jetPropagatorMark_degreeReserve _ _ _ (hdegree i)) hd

/-- Pay also for one differentiated activity of the same vertex.
Two independent degree reserves cover the choices of propagator and
activity without retaining a degree-dependent bound. -/
theorem jetPropagatorMark_activity_degreeReserve (N lines residual activities : ℕ)
    (h : lines + residual ≤ N) (ha : activities ≤ N) :
    ((lines : ℝ) + (residual : ℝ) ^ 2) * (activities : ℝ) *
      (4 / 5 : ℝ) ^ (N + N) ≤ 62500 := by
  have hp := jetPropagatorMark_degreeReserve N lines residual h
  have hA := jetPropagatorMark_degreeReserve N activities 0 (by simpa using ha)
  simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hA
  calc
    _ = (((lines : ℝ) + (residual : ℝ) ^ 2) * (4 / 5 : ℝ) ^ N) *
        ((activities : ℝ) * (4 / 5 : ℝ) ^ N) := by rw [pow_add]; ring
    _ ≤ 250 * 250 := mul_le_mul hp hA (by positivity) (by norm_num)
    _ = _ := by norm_num

end TiltedIsing.Impl.RG
