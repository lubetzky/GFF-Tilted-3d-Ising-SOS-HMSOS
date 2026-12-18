-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaPaths
import Mathlib.Tactic

/-!
# Continuity of minimum-path interpolation

The forest derivatives in the cube formula (source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]) are evaluated
at the minimum-path interpolation. For arbitrary real edge parameters, its
threshold definition clips path minima below at zero and above at one; hence
it is continuous on the entire parameter space, in particular on the cube.
-/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

variable {V : Type*}

lemma forestPathMinimum_le_one {G : SimpleGraph V} {i j : V}
    (p : G.Walk i j) (h : Sym2 V → ℝ) : forestPathMinimum h p ≤ 1 := by
  unfold forestPathMinimum
  induction p.edges with
  | nil => exact le_rfl
  | cons e es ih => exact (min_le_right _ _).trans ih

/-- Globally, threshold interpolation is the nonnegative clipped path minimum.
This strengthens the cube-only identification without changing its convention. -/
theorem forestInterpolation_eq_clipped_pathMinimum {G : SimpleGraph V}
    (hG : G.IsAcyclic) (h : Sym2 V → ℝ) {i j : V} (p : G.Walk i j)
    (hp : p.IsPath) :
    forestInterpolation G h i j = max 0 (forestPathMinimum h p) := by
  have heq : forestInterpolation G h i j =
      ∫ t in (0 : ℝ)..1, if t ≤ forestPathMinimum h p then (1 : ℝ) else 0 := by
    unfold forestInterpolation
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : t ≤ 1 := (Set.mem_uIcc.mp ht).elim And.right
      (fun ht => by linarith [ht.1, ht.2])
    simp only [forestThresholdMatrix, forestThreshold_reachable_iff hG h p hp,
      le_forestPathMinimum_iff, ht1, true_and]
  rw [heq]
  by_cases ha : 0 ≤ forestPathMinimum h p
  · rw [max_eq_right ha]
    exact integral_threshold_indicator ⟨ha, forestPathMinimum_le_one p h⟩
  · rw [max_eq_left (le_of_not_ge ha)]
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht0 : 0 ≤ t := (Set.mem_uIcc.mp ht).elim And.left
          (fun ht => by linarith [ht.1, ht.2])
        exact ite_eq_right (not_le_of_gt ((lt_of_not_ge ha).trans_le ht0))
      _ = 0 := by simp

theorem continuous_forestPathMinimum {G : SimpleGraph V} {i j : V}
    (p : G.Walk i j) : Continuous (fun h : Sym2 V → ℝ => forestPathMinimum h p) := by
  unfold forestPathMinimum
  induction p.edges with
  | nil => exact continuous_const
  | cons e es ih => exact (continuous_apply e).min ih

/-- Every entry of the actual forest interpolation matrix is continuous in
the edge parameters. -/
theorem continuous_forestInterpolation {G : SimpleGraph V} (hG : G.IsAcyclic)
    (i j : V) : Continuous (fun h : Sym2 V → ℝ => forestInterpolation G h i j) := by
  by_cases hr : G.Reachable i j
  · let p := hr.some.toPath
    have heq : (fun h : Sym2 V → ℝ => forestInterpolation G h i j) =
        fun h => max 0 (forestPathMinimum h p.val) := by
      funext h
      exact forestInterpolation_eq_clipped_pathMinimum hG h p.val p.property
    rw [heq]
    exact continuous_const.max (continuous_forestPathMinimum p.val)
  · simpa only [forestInterpolation_eq_zero_of_not_reachable G _ hr] using
      (continuous_const : Continuous (fun _ : Sym2 V → ℝ => (0 : ℝ)))

end TiltedIsing.Impl.RG
