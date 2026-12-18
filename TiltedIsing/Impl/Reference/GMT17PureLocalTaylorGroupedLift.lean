-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorGroupedReserve
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftedResidual

/-! # Common lift of the blocks on a labelled BBF tree

Each occurrence is first lifted relative to its own block anchor. The
block periods then propagate along the tree so that the contracted pair
on each edge has the nearest displacement. All residual entries can
use these same occurrence lifts.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable {r : ℕ}
  (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})

/-- Assign periods to the block anchors, starting at the zero vertex. -/
noncomputable def groupedAnchorPeriod (step : Fin r → ℤ × ℤ) (v : Fin (r+1)) : ℤ × ℤ :=
  if hv : v = 0 then 0
  else
    let j := v.pred hv
    have hp : (firstTreeWickGraph T.val).dist 0 (firstTreeLabelledParent T j) <
        (firstTreeWickGraph T.val).dist 0 v := by
      have h := (firstTreeLabelledParent_spec T j).2
      rw [show j.succ = v from Fin.succ_pred v hv] at h
      omega
    groupedAnchorPeriod step (firstTreeLabelledParent T j) + step j
termination_by (firstTreeWickGraph T.val).dist 0 v

/-- The periods at the ends of a selected line differ by the prescribed step. -/
theorem groupedAnchorPeriod_succ (step : Fin r → ℤ × ℤ) (j : Fin r) :
    groupedAnchorPeriod T step j.succ =
      groupedAnchorPeriod T step (firstTreeLabelledParent T j) + step j := by
  conv_lhs => rw [groupedAnchorPeriod]
  simp only [Fin.succ_ne_zero, dite_false, Fin.pred_succ]

variable (L : ℝ) (anchor : Fin (r+1) → ℝ × ℝ) (a b : Fin r → ℝ × ℝ)

/-- Adjust the period of a child so the chosen contraction line is short,
including the local periods of its two occurrences. -/
noncomputable def groupedLiftStep (j : Fin r) : ℤ × ℤ :=
  nearestTaylorPeriod L (b j - a j) +
    nearestTaylorPeriod L (a j - anchor (firstTreeLabelledParent T j)) -
    nearestTaylorPeriod L (b j - anchor j.succ)

/-- Total period removed from an occurrence on the common block lift. -/
noncomputable def groupedLiftPeriod (v : Fin (r+1)) (x : ℝ × ℝ) : ℤ × ℤ :=
  groupedAnchorPeriod T (groupedLiftStep T L anchor a b) v +
    nearestTaylorPeriod L (x - anchor v)

/-- Lift an occurrence using its block period and its own displacement
from the block anchor. -/
noncomputable def groupedLiftPoint (v : Fin (r+1)) (x : ℝ × ℝ) : ℝ × ℝ :=
  let p := groupedLiftPeriod T L anchor a b v x
  x - (L * (p.1 : ℝ), L * (p.2 : ℝ))

/-- On every selected tree line the common lift realizes the nearest
quotient displacement, including ties at the boundary. -/
theorem groupedLiftPoint_edge (j : Fin r) :
    groupedLiftPoint T L anchor a b j.succ (b j) -
      groupedLiftPoint T L anchor a b (firstTreeLabelledParent T j) (a j) =
      nearestTaylorDisplacement L (b j - a j) := by
  simp only [groupedLiftPoint, groupedLiftPeriod, groupedAnchorPeriod_succ, groupedLiftStep,
    nearestTaylorDisplacement]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Int.cast_add, Int.cast_sub] <;> ring

/-- An occurrence pair within a block is separated by at most the sum
of its two quotient distances to the block anchor. -/
theorem dist_groupedLiftPoint_same_block (hL : 0 < L) (v : Fin (r+1)) (x y : ℝ × ℝ) :
    dist (groupedLiftPoint T L anchor a b v x) (groupedLiftPoint T L anchor a b v y) ≤
      quotientRadius L (x - anchor v) + quotientRadius L (y - anchor v) := by
  have h (u : ℝ × ℝ) :
      groupedLiftPoint T L anchor a b v u =
        nearestTaylorDisplacement L (u - anchor v) +
          groupedLiftPoint T L anchor a b v (anchor v) := by
    simp only [groupedLiftPoint, groupedLiftPeriod, sub_self, nearestTaylorDisplacement]
    have hz : nearestTaylorPeriod L (0 : ℝ × ℝ) = 0 := by
      simp [nearestTaylorPeriod]
    rw [hz, add_zero]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Int.cast_add] <;> ring
  rw [h x, h y, dist_add_right, dist_eq_norm, ← norm_nearestTaylorDisplacement hL,
    ← norm_nearestTaylorDisplacement hL]
  exact norm_sub_le _ _

/-- A selected line lies in the short box on its common lift. -/
theorem norm_groupedLiftPoint_edge_le_half (hL : 0 < L) (j : Fin r) :
    ‖groupedLiftPoint T L anchor a b j.succ (b j) -
      groupedLiftPoint T L anchor a b (firstTreeLabelledParent T j) (a j)‖ ≤ L/2 := by
  rw [groupedLiftPoint_edge, norm_nearestTaylorDisplacement hL]
  have h (x : ℝ) : circDist L x ≤ L/2 := by
    rw [circDist_eq_abs_sub_round hL,
      show x - L * (round (x/L) : ℝ) = L * (x/L - (round (x/L) : ℝ)) by field_simp,
      abs_mul, abs_of_pos hL]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round (x/L)) hL.le]
  exact max_le (h _) (h _)

/-- The diameter of a lifted block costs at most twice the quotient
diameter, independently of the number of legs in that block. -/
theorem diam_groupedLiftPoint_image_le (hL : 0 < L) (v : Fin (r+1))
    (X : Finset (ℝ × ℝ)) (hx : anchor v ∈ X) :
    Metric.diam (↑(X.image (groupedLiftPoint T L anchor a b v)) : Set (ℝ × ℝ)) ≤
      2 * Metric.diam (↑(X.image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L)) := by
  classical
  let Y := X.image (taylorTorusPoint L)
  have hz (x : ℝ × ℝ) (hx' : x ∈ X) :
      quotientRadius L (x - anchor v) ≤
        Metric.diam (↑Y : Set (AddCircle L × AddCircle L)) := by
    rw [← dist_taylorTorusPoint hL]
    exact Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
      (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hx')
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro y hy z hz'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz')
  linarith [dist_groupedLiftPoint_same_block T L anchor a b hL v u w, hz u hu, hz w hw]

/-- The original kernel is the lifted kernel times the relative period
sign, with a single period assigned to each occurrence. -/
theorem torusProbeKernel_sub_eq_groupedLiftPoint (c0 : ℝ) (hL : L ≠ 0)
    (m : ℝ × ℝ → ℂ) (v w : Fin (r+1)) (x y : ℝ × ℝ) :
    torusProbeKernel c0 L m (y - x) =
      imageSign (groupedLiftPeriod T L anchor a b w y - groupedLiftPeriod T L anchor a b v x) *
        torusProbeKernel c0 L m
          (groupedLiftPoint T L anchor a b w y - groupedLiftPoint T L anchor a b v x) := by
  let p := groupedLiftPeriod T L anchor a b w y - groupedLiftPeriod T L anchor a b v x
  have h : y - x =
      (groupedLiftPoint T L anchor a b w y - groupedLiftPoint T L anchor a b v x) +
        (L * (p.1 : ℝ), L * (p.2 : ℝ)) := by
    apply Prod.ext <;>
      simp only [groupedLiftPoint, p, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Int.cast_sub] <;> ring
  conv_lhs => rw [h]
  rw [torusProbeKernel_add_period c0 hL]

end TiltedIsing.Impl.Reference.GMT20Parameters
