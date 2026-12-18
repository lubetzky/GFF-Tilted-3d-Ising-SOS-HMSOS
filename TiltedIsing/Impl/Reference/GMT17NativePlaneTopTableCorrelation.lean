-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableEvaluation
import TiltedIsing.Impl.Reference.GMT17NativeLinePower
import Mathlib.Tactic

/-! # Convergent position sums for the two-plaquette table

The original-field lines are summable in position. This proves
absolute convergence for each parity-restricted correlation and
permits summing the finite signed table before the position sum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The physical top-shell line is absolutely summable on the plane. -/
theorem planeTopPhysicalLine_norm_summable :
    Summable (fun x : Position => ‖planeTopPhysicalLine x‖) := by
  obtain ⟨M, hM, hM₀, hb⟩ := planeCovariance_powerMoment_majorant 0 0 (ρ := 0) le_rfl zero_lt_one
  have hline (x : Position) (γ : Fin 4) : ‖planeCovariance 0 0 (x, γ) (0, γ)‖ ≤ M x := by
    have he : planeCovariance 0 0 (x, γ) (0, γ) = planeCovariance 0 0 (0, γ) (-x, γ) := by
      simp only [planeCovariance, ite_true, sub_zero, zero_sub, neg_neg]
    rw [he]
    simpa only [pow_zero, one_mul] using hb 0 (by simp) γ γ x
  refine (hM.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  have h₀ := hline x 0
  have h₁ := hline x 1
  have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [planeTopPhysicalLine_eq_chiral_pair]
  split_ifs
  · rw [norm_mul, h₂]
    linarith [norm_add_le (planeCovariance 0 0 (x, 0) (0, 0)) (planeCovariance 0 0 (x, 1) (0, 1))]
  · rw [norm_mul, h₂]
    linarith [norm_sub_le (planeCovariance 0 0 (x, 0) (0, 0)) (planeCovariance 0 0 (x, 1) (0, 1))]
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (hM₀ x)

/-- The two-cross line product at a relative position in its declared
parity class. The signed displacement follows the order of the pair
of coordinate shifts in the table. -/
noncomputable def planeTopCorrelationTerm (p d x : Position) : ℂ :=
  if (x.1 % 2, x.2 % 2) = p then planeTopPhysicalLine x * planeTopPhysicalLine (x - d) else 0

/-- Each parity-restricted two-line position sum is absolutely convergent. -/
theorem planeTopCorrelationTerm_norm_summable (p d : Position) :
    Summable (fun x : Position => ‖planeTopCorrelationTerm p d x‖) := by
  let L := ∑' x : Position, ‖planeTopPhysicalLine x‖
  have hn (x : Position) : ‖planeTopPhysicalLine x‖ ≤ L := by
    simpa only [Finset.sum_singleton] using
      planeTopPhysicalLine_norm_summable.sum_le_tsum {x} (fun _ _ => norm_nonneg _)
  refine (planeTopPhysicalLine_norm_summable.mul_right L).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  unfold planeTopCorrelationTerm
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))

/-- The original signed two-cross table may be summed before the
position sum, with each table entry retaining its own displacement. -/
theorem topPairedSignTable_hasSum :
    HasSum (fun x : Position => (topPairedSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum)
      (topPairedSignTable.map (fun dc =>
        (dc.2 : ℂ) * ∑' x, planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum := by
  generalize topPairedSignTable = t
  induction t with
  | nil => exact hasSum_zero
  | cons dc t ih =>
    have h := (planeTopCorrelationTerm_norm_summable dc.1.1 dc.1.2).of_norm.hasSum
    simpa only [List.map_cons, List.sum_cons] using (h.mul_left (dc.2 : ℂ)).add ih

end TiltedIsing.Impl.Reference.GMT17Native
