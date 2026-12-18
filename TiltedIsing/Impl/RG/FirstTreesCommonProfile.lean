-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # A common normalized summable profile for finitely many kernels

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Ordinary and restricted three-neighbor external
kernels form a fixed finite family. Normalizing by their genuine
summable norms retains the small external cost at a marked occurrence.
Zero norms require no extra premise: nonnegativity forces every
value of that member to be zero.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Common normalized envelope of a finite family of nonnegative
summable profiles, used for the marked external convolution in
Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. -/
noncomputable def firstTreeCommonProfile {I X : Type*} [Fintype I]
    (q : I → X → ℝ) (x : X) : ℝ :=
  ∑ i, q i x/(∑' y, q i y)

theorem firstTreeCommonProfile_nonneg {I X : Type*} [Fintype I]
    (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x) (x : X) :
    0 ≤ firstTreeCommonProfile q x := by
  apply Finset.sum_nonneg
  intro i hi
  exact div_nonneg (hq i x) (tsum_nonneg (hq i))

theorem firstTreeCommonProfile_summable {I X : Type*} [Fintype I]
    (q : I → X → ℝ) (hs : ∀ i, Summable (q i)) :
    Summable (firstTreeCommonProfile q) := by
  exact summable_sum (fun i _ => (hs i).div_const _)

/-- Every member pays the same common profile with exactly its own
norm. This includes a member of norm zero without a division premise. -/
theorem firstTreeCommonProfile_dominates {I X : Type*} [Fintype I]
    (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x) (hs : ∀ i, Summable (q i))
    (i : I) (x : X) :
    q i x ≤ (∑' y, q i y)*firstTreeCommonProfile q x := by
  have hnorm : 0 ≤ ∑' y, q i y := tsum_nonneg (hq i)
  have hterm : q i x ≤ ∑' y, q i y := (hs i).le_tsum x (fun y _ => hq i y)
  by_cases hz : (∑' y, q i y) = 0
  · rw [hz,zero_mul]
    simpa only [hz] using hterm
  have hsingle : q i x/(∑' y, q i y) ≤ firstTreeCommonProfile q x :=
    Finset.single_le_sum (fun j _ => div_nonneg (hq j x) (tsum_nonneg (hq j)))
      (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_left hsingle hnorm
  simpa only [mul_div_cancel₀ _ hz] using hmul

/-- The total mass is at most the number of kernel types, independently
of their amplitudes and of any cancellations within one kernel. -/
theorem firstTreeCommonProfile_tsum_le {I X : Type*} [Fintype I]
    (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x) (hs : ∀ i, Summable (q i)) :
    (∑' x, firstTreeCommonProfile q x) ≤ Fintype.card I := by
  change (∑' x, ∑ i, q i x/(∑' y, q i y)) ≤ Fintype.card I
  rw [Summable.tsum_finsetSum (fun i _ => (hs i).div_const _)]
  calc
    _ = ∑ i, (∑' x, q i x)/(∑' y, q i y) := by simp_rw [tsum_div_const]
    _ ≤ ∑ _i : I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hz : (∑' y, q i y) = 0
      · simp [hz]
      · rw [div_self hz]
    _ = _ := by simp

end TiltedIsing.Impl.RG
