-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthGrouping

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceActivityCaps
import Mathlib.Tactic
import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # Sum the covariance part of a fresh scalar switch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- Sum the actual covariance-marked rows at every arity and allocation.
The inherited allocation summation bounds this series by taking one selected
index and its mark activity equal to one. The tagged provider retains its
activity even when that activity vanishes. -/
theorem covarianceVacuumSeries_le_of_childActivities
    (word : SourceWord) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : lam * δ ≤ 1) (G q : ENNReal) (tag : Bool)
    (B : ∀ r, (Fin word.length → Fin (r + 1)) → Bool → Fin (r + 1) → ENNReal)
    (hB : ∀ r owner flag i,
        B r owner flag i ≤
          (if flag then q else if (subword word owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword word owner i).length) :
    let W (r : ℕ) (owner : Fin word.length → Fin (r + 1)) :=
      ENNReal.ofReal ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
        ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
    (∑' r : ℕ, ∑ owner, W r owner *
      (if tag then ∑ p, ∏ i, B r owner (i == p) i else ∏ i, B r owner false i)) ≤
      G ^ word.length * ((if tag then q else 1) *
        (ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro W
  let B' r owner (k : Fin (r + 1)) flag i := if k = 0 then B r owner flag i else 0
  have hb' r owner (k : Fin (r + 1)) flag i :
      B' r owner k flag i ≤ (if i = k then (1 : ENNReal) else 1) *
        (if flag then q else if i ≠ k ∧ (subword word owner i).length = 0 then ENNReal.ofReal δ else 1) *
        G ^ (subword word owner i).length := by
    simp only [ite_self, one_mul, B']
    split
    · refine (hB r owner flag i).trans (mul_le_mul_left ?_ _)
      have hδ' : ENNReal.ofReal δ ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδ₁
      by_cases hf : flag = true <;> by_cases hz : (subword word owner i).length = 0 <;>
        by_cases hi : i = k <;> simp [hf, hz, hi] <;> split
      all_goals first | exact hδ' | exact le_rfl
    · exact zero_le
  have h := inheritedVacuumSeries_le_of_childActivities word hlam hδ hδ₁ hsmall G q 1 tag B' hb'
  refine le_trans ?_ (by simpa only [mul_one] using h)
  apply ENNReal.tsum_le_tsum
  intro r
  apply Finset.sum_le_sum
  intro owner _
  refine le_trans ?_ (Finset.single_le_sum (f := fun k : Fin (r + 1) => W r owner *
    (if tag then ∑ p, ∏ i, B' r owner k (i == p) i else ∏ i, B' r owner k false i))
    (fun _ _ => zero_le) (Finset.mem_univ 0))
  simp only [B', eq_self, ite_true, le_rfl]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
