-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDisplacedRow
import Mathlib.Tactic

/-! # Lattice paths inside the marked child's coordinate box -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Walk in the first coordinate of the source displacement. -/
@[expose] def sourceDisplacementHorizontal (u : ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  (u.1.sign * (j : ℤ), 0)

/-- Continue in the second coordinate from the end of the first part. -/
@[expose] def sourceDisplacementVertical (u : ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  (u.1, u.2.sign * (j : ℤ))

private theorem sign_mul_in_coordinate_interval (u : ℤ) {j : ℕ} (hj : j ≤ u.natAbs) :
    u.sign * (j : ℤ) ∈ Set.uIcc 0 u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hj' : (j : ℤ) ≤ -u := by omega
    rw [Set.uIcc_of_ge h.le, Int.sign_eq_neg_one_of_neg h, neg_one_mul]
    exact ⟨by omega, by omega⟩
  · have : j = 0 := by simpa using hj
    simp [this]
  · have hj' : (j : ℤ) ≤ u := by omega
    rw [Set.uIcc_of_le h.le, Int.sign_eq_one_of_pos h, one_mul]
    exact ⟨by omega, hj'⟩

/-- Every intermediate displacement stays between the source and the
marked position in both coordinates, including the endpoints of a step. -/
theorem sourceDisplacementAxis_mem_box (u : ℤ × ℤ) :
    (∀ j ≤ u.1.natAbs, sourceDisplacementHorizontal u j ∈ Set.uIcc 0 u.1 ×ˢ Set.uIcc 0 u.2) ∧
    (∀ j ≤ u.2.natAbs, sourceDisplacementVertical u j ∈ Set.uIcc 0 u.1 ×ˢ Set.uIcc 0 u.2) := by
  exact ⟨fun j hj => ⟨sign_mul_in_coordinate_interval u.1 hj, Set.left_mem_uIcc⟩,
    fun j hj => ⟨Set.right_mem_uIcc, sign_mul_in_coordinate_interval u.2 hj⟩⟩

/-- The displacement of either endpoint of a shell entry can be telescoped
through adjacent lattice sites inside the coordinate box. In the first sum
every increment is `(sign u.1, 0)`, and in the second all are
`(0, sign u.2)`. This lets each term use its own actual line length. -/
theorem sourceShellLine_sub_eq_axis_sum (g : ℤ × ℤ → ℂ) (x u : ℤ × ℤ) :
    g (x + u) - g x =
      (∑ j ∈ Finset.range u.1.natAbs,
        (g (x + sourceDisplacementHorizontal u (j + 1)) -
          g (x + sourceDisplacementHorizontal u j))) +
      ∑ j ∈ Finset.range u.2.natAbs,
        (g (x + sourceDisplacementVertical u (j + 1)) -
          g (x + sourceDisplacementVertical u j)) := by
  rw [Finset.sum_range_sub (fun j => g (x + sourceDisplacementHorizontal u j)),
    Finset.sum_range_sub (fun j => g (x + sourceDisplacementVertical u j))]
  have hh : sourceDisplacementHorizontal u u.1.natAbs = (u.1, 0) := by
    unfold sourceDisplacementHorizontal
    rw [Int.sign_mul_natAbs]
  have hv : sourceDisplacementVertical u u.2.natAbs = u := by
    unfold sourceDisplacementVertical
    rw [Int.sign_mul_natAbs]
  rw [hh, hv]
  simp only [sourceDisplacementHorizontal, sourceDisplacementVertical, Nat.cast_zero, mul_zero,
    show ((0, 0) : ℤ × ℤ) = 0 from rfl, add_zero]
  abel

/-- In the product norm, adding a point between two members of a bounded
set coordinate by coordinate leaves its diameter unchanged. This permits
the selected line in the spatial gluing bound to start at any intermediate
lattice step while the marked child still pays its original diameter. -/
theorem sourceDisplacementBox_diam_insert
    {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S) {a b y : ℝ × ℝ}
    (ha : a ∈ S) (hb : b ∈ S)
    (hy : y ∈ Set.uIcc a.1 b.1 ×ˢ Set.uIcc a.2 b.2) :
    Metric.diam (insert y S) = Metric.diam S := by
  have hdist (z : ℝ × ℝ) (hz : z ∈ S) : dist y z ≤ Metric.diam S := by
    have hpoint (v : ℝ × ℝ) (hv : v ∈ S) :
        |v.1 - z.1| ≤ Metric.diam S ∧ |v.2 - z.2| ≤ Metric.diam S := by
      have h := Metric.dist_le_diam_of_mem hS hv hz
      rw [dist_eq_norm, Prod.norm_def] at h
      exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    have hcoord {A B Y Z : ℝ} (hY : Y ∈ Set.uIcc A B)
        (hA : |A - Z| ≤ Metric.diam S) (hB : |B - Z| ≤ Metric.diam S) :
        |Y - Z| ≤ Metric.diam S := by
      rw [abs_le] at hA hB ⊢
      change min A B ≤ Y ∧ Y ≤ max A B at hY
      have hlow := (le_min (by linarith : Z - Metric.diam S ≤ A)
        (by linarith : Z - Metric.diam S ≤ B)).trans hY.1
      have hhigh := hY.2.trans (max_le (by linarith : A ≤ Metric.diam S + Z)
        (by linarith : B ≤ Metric.diam S + Z))
      exact ⟨by linarith, by linarith⟩
    rw [dist_eq_norm, Prod.norm_def]
    exact max_le (hcoord hy.1 (hpoint a ha).1 (hpoint b hb).1)
      (hcoord hy.2 (hpoint a ha).2 (hpoint b hb).2)
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro u hu v hv
    rcases Set.mem_insert_iff.mp hu with he | hu
    · subst u
      rcases Set.mem_insert_iff.mp hv with he | hv
      · subst v
        simp [Metric.diam_nonneg]
      · exact hdist v hv
    · rcases Set.mem_insert_iff.mp hv with he | hv
      · subst v
        simpa only [dist_comm u y] using hdist u hu
      · exact Metric.dist_le_diam_of_mem hS hu hv
  · exact Metric.diam_mono (Set.subset_insert _ _) (hS.insert _)

end TiltedIsing.Impl.RG
