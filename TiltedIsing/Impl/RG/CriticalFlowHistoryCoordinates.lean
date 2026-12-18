-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTailContraction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Recovering the quartic history and its infrared limit (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section

open Filter
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG

/-- Recover the increments from the weighted Banach coordinates. -/
@[expose] noncomputable def criticalHistoryIncrement
    (m : CriticalBoundedSequence ℝ) (j : ℕ) : ℝ :=
  criticalTailRatio ^ j * m j

/-- Reconstruct the affine quartic history with initial value t, as in
the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. -/
@[expose] noncomputable def criticalHistoryQuartic
    (t : ℝ) (m : CriticalBoundedSequence ℝ) (j : ℕ) : ℝ :=
  t + ∑ k ∈ Finset.range j, criticalHistoryIncrement m k

theorem criticalHistoryQuartic_zero (t : ℝ) (m : CriticalBoundedSequence ℝ) :
    criticalHistoryQuartic t m 0 = t := by simp [criticalHistoryQuartic]

theorem criticalHistoryQuartic_step (t : ℝ) (m : CriticalBoundedSequence ℝ) (j : ℕ) :
    criticalHistoryQuartic t m (j + 1) - criticalHistoryQuartic t m j =
      criticalHistoryIncrement m j := by
  rw [criticalHistoryQuartic, criticalHistoryQuartic, Finset.sum_range_succ]
  ring

theorem criticalHistoryIncrement_abs_le (m : CriticalBoundedSequence ℝ) (j : ℕ) :
    |criticalHistoryIncrement m j| ≤ criticalTailRatio ^ j * ‖m‖ := by
  rw [criticalHistoryIncrement, abs_mul, abs_of_nonneg (pow_nonneg criticalTailRatio_pos.le j)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero m j)
    (pow_nonneg criticalTailRatio_pos.le _)

theorem criticalHistoryIncrement_summable (m : CriticalBoundedSequence ℝ) :
    Summable (criticalHistoryIncrement m) :=
  ((summable_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one).mul_right
    ‖m‖).of_norm_bounded (fun j => by
      simpa only [Real.norm_eq_abs] using criticalHistoryIncrement_abs_le m j)

/-- The limit is obtained by summing the absolutely convergent increments. -/
@[expose] noncomputable def criticalHistoryQuarticLimit
    (t : ℝ) (m : CriticalBoundedSequence ℝ) : ℝ :=
  t + ∑' j, criticalHistoryIncrement m j

theorem criticalHistoryQuartic_tendsto (t : ℝ) (m : CriticalBoundedSequence ℝ) :
    Tendsto (criticalHistoryQuartic t m) atTop (𝓝 (criticalHistoryQuarticLimit t m)) :=
  tendsto_const_nhds.add (criticalHistoryIncrement_summable m).hasSum.tendsto_sum_nat

/-- The quartic tail estimate in eq. (5.19) [`eq:critical-flow-estimate`] with the explicit geometric constant. -/
theorem criticalHistoryQuartic_tail_le (t : ℝ) (m : CriticalBoundedSequence ℝ) (j : ℕ) :
    |criticalHistoryQuartic t m j - criticalHistoryQuarticLimit t m| ≤
      criticalFlowHistoryDecayConstant * ‖m‖ * criticalTailRatio ^ j := by
  have ht := (criticalHistoryIncrement_summable m).sum_add_tsum_nat_add j
  have hdiff : criticalHistoryQuartic t m j - criticalHistoryQuarticLimit t m =
      -(∑' n, criticalHistoryIncrement m (n + j)) := by
    unfold criticalHistoryQuartic criticalHistoryQuarticLimit
    rw [← ht]
    ring
  rw [hdiff, abs_neg, ← Real.norm_eq_abs]
  apply tsum_of_norm_bounded
    (((hasSum_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one).mul_right
      ‖m‖).mul_right (criticalTailRatio ^ j))
  intro n
  rw [Real.norm_eq_abs]
  calc
    _ ≤ criticalTailRatio ^ (n + j) * ‖m‖ := criticalHistoryIncrement_abs_le m _
    _ = criticalTailRatio ^ n * ‖m‖ * criticalTailRatio ^ j := by rw [pow_add]; ring

theorem criticalHistoryQuarticLimit_sub_initial_le (t : ℝ) (m : CriticalBoundedSequence ℝ) :
    |criticalHistoryQuarticLimit t m - t| ≤ criticalFlowHistoryDecayConstant * ‖m‖ := by
  simpa [criticalHistoryQuartic_zero, abs_sub_comm] using criticalHistoryQuartic_tail_le t m 0

/-- The quartic history lies in the small-history polydisc of the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. -/
theorem criticalHistoryQuartic_abs_le (t : ℝ) (m : CriticalBoundedSequence ℝ) (j : ℕ) :
    |criticalHistoryQuartic t m j| ≤ |t| + criticalFlowHistoryDecayConstant * ‖m‖ := by
  have hr := criticalTailRatio_pos.le
  have hgeom := (summable_geometric_of_lt_one hr criticalTailRatio_lt_one).sum_le_tsum
    (Finset.range j) (fun k _ => pow_nonneg hr k)
  rw [tsum_geometric_of_lt_one hr criticalTailRatio_lt_one] at hgeom
  calc
    _ ≤ |t| + |∑ k ∈ Finset.range j, criticalHistoryIncrement m k| :=
      abs_add_le _ _
    _ ≤ |t| + ∑ k ∈ Finset.range j, |criticalHistoryIncrement m k| :=
      add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ |t| + (∑ k ∈ Finset.range j, criticalTailRatio ^ k) * ‖m‖ := by
      rw [Finset.sum_mul]
      exact add_le_add_right (Finset.sum_le_sum fun k _ => criticalHistoryIncrement_abs_le m k) _
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)) _

end TiltedIsing.Impl.RG
