-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
public import TiltedIsing.Impl.Reference.GMT17NativePlaneImages
import TiltedIsing.Impl.Reference.GMT17NativeBareContourMoment
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Degree summation with the bare spatial reserve

A rooted contour spends any fixed number of displacement moments
and any fixed exponential field reserve on one coupling interval.
The bound is uniform in which occurrence, position and color is pinned.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The maximum of one plus the displacement norm over pairs in the
bare vertex. -/
noncomputable def planeBareWordMoment {n : ℕ} (w : Fin (n + 1) → Leg) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup'
    Finset.univ_nonempty fun ij => 1 + ‖realPosition ((w ij.1).1 - (w ij.2).1)‖

theorem planeBareWordMoment_nonneg {n : ℕ} (w : Fin (n + 1) → Leg) :
    0 ≤ planeBareWordMoment w := by
  unfold planeBareWordMoment
  exact (show 0 ≤ 1 + ‖realPosition ((w 0).1 - (w 0).1)‖ by positivity).trans
    (Finset.le_sup' (f := fun ij : Fin (n + 1) × Fin (n + 1) =>
      1 + ‖realPosition ((w ij.1).1 - (w ij.2).1)‖) (Finset.mem_univ (0, 0)))

private theorem norm_realPosition_le_taxicab (x : Position) :
    ‖realPosition x‖ ≤ ((|x.1| + |x.2| : ℤ) : ℝ) := by
  rw [realPosition, Prod.norm_def, max_le_iff]
  constructor
  · simpa only [Real.norm_eq_abs, Int.cast_add, Int.cast_abs] using
      (le_add_of_nonneg_right (abs_nonneg (x.2 : ℝ)) : |(x.1 : ℝ)| ≤ _)
  · simpa only [Real.norm_eq_abs, Int.cast_add, Int.cast_abs] using
      (le_add_of_nonneg_left (abs_nonneg (x.1 : ℝ)) : |(x.2 : ℝ)| ≤ _)

private theorem planeBareDisplacements_norm_le {k : ℕ} {x : Position}
    (hx : x ∈ planeBareDisplacements k) : ‖realPosition x‖ ≤ (k : ℝ) + 1 := by
  classical
  cases k with
  | zero => simp [planeBareDisplacements] at hx
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
      refine (norm_realPosition_le_taxicab _).trans ?_
      fin_cases i <;> fin_cases j <;> norm_num [plaquetteOffset, e₁, e₂]
    | succ k =>
      obtain ⟨⟨b, i, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
      refine (norm_realPosition_le_taxicab _).trans ?_
      have h := contourOffset_firstMoment_le b i j
      exact_mod_cast h

/-- A nonzero bare plane kernel of degree index k has contour diameter
at most k+1 in the coordinate norm. -/
theorem planeBareWordMoment_le_of_nonzero (a : ℝ) {k : ℕ}
    (w : Fin (2 * (k + 1)) → Leg) (hw : planeBare a k w ≠ 0) :
    planeBareWordMoment w ≤ (k : ℝ) + 2 := by
  have hu := right_ne_zero_of_mul (planeBare_eq_coordinate_pow_mul a k w ▸ hw)
  apply Finset.sup'_le
  intro ij _
  have h := planeBareDisplacements_norm_le
    (planeBareUnit_sub_mem_displacements hu ij.1 ij.2)
  linarith

private theorem bareWeightedDegree_sum_le (R : ℝ) (hR : 0 ≤ R) (p : ℕ) (a : ℝ)
    (k : ℕ) (q : Fin (2 * (k + 1))) (g : Leg)
    (P : Finset (PlanePinnedWord (2 * (k + 1)) q g)) :
    (∑ w ∈ P, R ^ (2 * (k + 1)) * planeBareWordMoment w.1 ^ p *
      ‖planeBare a k w.1‖) ≤
      (32 * R ^ 2) * ((k : ℝ) + 2) ^ p * (|bareCoordinate a| * R ^ 2 / 2) ^ k := by
  calc
    _ ≤ ∑ w ∈ P, (R ^ (2 * (k + 1)) * ((k : ℝ) + 2) ^ p) * ‖planeBare a k w.1‖ := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : planeBare a k w.1 = 0
      · simp [hw]
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR _)
        exact pow_le_pow_left₀ (planeBareWordMoment_nonneg _)
          (planeBareWordMoment_le_of_nonzero a w.1 hw) _
    _ ≤ (R ^ (2 * (k + 1)) * ((k : ℝ) + 2) ^ p) *
          (2 * (|bareCoordinate a| / 32) ^ k * 4 ^ (2 * (k + 1))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (planeBare_pinned_sum_norm_le a q g P) (by positivity)
    _ = _ := by
      rw [pow_mul, pow_succ', show (4 : ℝ) ^ (2 * (k + 1)) = 16 * 16 ^ k by
        rw [pow_mul, pow_succ']; norm_num]
      rw [show |bareCoordinate a| * R ^ 2 / 2 = R ^ 2 * (|bareCoordinate a| / 32) * 16 by ring,
        mul_pow, mul_pow]
      ring

private theorem bareWeightedDegree_next_le (R : ℝ) (hR : 0 ≤ R) (p : ℕ) (a : ℝ)
    (hbase : |bareCoordinate a| * R ^ 2 / 2 ≤ 1 / 2) (k : ℕ)
    (q : Fin (2 * (k + 1 + 1))) (g : Leg)
    (P : Finset (PlanePinnedWord (2 * (k + 1 + 1)) q g)) :
    (∑ w ∈ P, R ^ (2 * (k + 1 + 1)) * planeBareWordMoment w.1 ^ p *
      ‖planeBare a (k + 1) w.1‖) ≤
      ((16 * R ^ 4) * ((k : ℝ) + 3) ^ p * (1 / 2 : ℝ) ^ k) * |bareCoordinate a| := by
  refine (bareWeightedDegree_sum_le R hR p a (k + 1) q g P).trans ?_
  let t := |bareCoordinate a| * R ^ 2 / 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  change (32 * R ^ 2) * (((k + 1 : ℕ) : ℝ) + 2) ^ p * t ^ (k + 1) ≤ _
  rw [pow_succ t k]
  calc
    _ ≤ (32 * R ^ 2) * (((k + 1 : ℕ) : ℝ) + 2) ^ p * ((1 / 2 : ℝ) ^ k * t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hbase k) ht) (by positivity)
    _ = _ := by simp only [t, Nat.cast_add, Nat.cast_one]; ring

end TiltedIsing.Impl.Reference.GMT17Native
