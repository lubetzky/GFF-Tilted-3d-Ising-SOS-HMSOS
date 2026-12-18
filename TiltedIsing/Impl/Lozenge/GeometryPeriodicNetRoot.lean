-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetMeasure

/-!
# A specified elementary triangle as net root

The root in the proof of Lemma 3.9 [`lem:periodic-unions`], is an elementary triangle
of the existing honeycomb quotient. Its lifts are the closed
`triangleRegion`s. This file bounds the number of net cells it can meet.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric

/-- A region contained in a radius-`l` flat ball meets at most 49 net cells.
Closed-ball containment includes the boundary contacts of the closed cells. -/
theorem FlatTorusNet.occupiedCells_card_le_of_small_region {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (c : FlatDiagonalTorus n Θ₁ Θ₂)
    (hW : ∀ x ∈ W, flatTorusDist n Θ₁ Θ₂ x c ≤ l) :
    (N.occupiedCells W).card ≤ 49 := by
  classical
  apply N.nearby_centers_card_le hl _ (Finset.filter_subset _ _) c
  intro d hd
  obtain ⟨x, hxW, hxd⟩ := (Finset.mem_filter.mp hd).2
  have hxd' : flatTorusDist n Θ₁ Θ₂ x d ≤ l := N.cell_subset_closedBall d hxd
  have hxc := hW x hxW
  have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ d)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x) (orthonormalTorusEquiv n Θ₁ Θ₂ c)
  have hsym := dist_comm (orthonormalTorusEquiv n Θ₁ Θ₂ d)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x)
  change flatTorusDist n Θ₁ Θ₂ d c ≤
    flatTorusDist n Θ₁ Θ₂ d x + flatTorusDist n Θ₁ Θ₂ x c at htri
  change flatTorusDist n Θ₁ Θ₂ d x = flatTorusDist n Θ₁ Θ₂ x d at hsym
  linarith

/-- Each elementary triangle is within distance two of its integer
anchor in the actual triangular metric induced by Υ. -/
theorem triangleRegion_anchor_dist_le_two (v : HexVertex) {x : DiagonalPoint}
    (hx : x ∈ triangleRegion v) :
    dist (diagonalEuclidean x) (diagonalEuclidean (latticePoint v.1)) ≤ 2 := by
  have h := triangleRegion_subset_square v hx
  have h₁ : 0 ≤ x.1 - (latticePoint v.1).1 ∧ x.1 - (latticePoint v.1).1 ≤ 1 := by
    have hlow := h.1.1
    have hhigh := h.2.1
    change x.1 ≤ (latticePoint v.1).1 + 1 at hhigh
    constructor <;> linarith
  have h₂ : 0 ≤ x.2 - (latticePoint v.1).2 ∧ x.2 - (latticePoint v.1).2 ≤ 1 := by
    have hlow := h.1.2
    have hhigh := h.2.2
    change x.2 ≤ (latticePoint v.1).2 + 1 at hhigh
    constructor <;> linarith
  have hsq := diagonalEuclidean_dist_sq x (latticePoint v.1)
  dsimp only [triangularDistanceSq] at hsq
  have hs₁ : (x.1 - (latticePoint v.1).1) ^ 2 ≤ 1 := by nlinarith
  have hs₂ : (x.2 - (latticePoint v.1).2) ^ 2 ≤ 1 := by nlinarith
  have hprod := mul_nonneg h₁.1 h₂.1
  nlinarith [dist_nonneg (x := diagonalEuclidean x)
    (y := diagonalEuclidean (latticePoint v.1))]

/-- The specified elementary triangle of the proof of Lemma 3.9 [`lem:periodic-unions`] meets a uniformly
bounded number of net cells. It can cross a period boundary; no choice of
fundamental domain enters the argument. -/
theorem FlatTorusNet.root_triangle_cells_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l) (v : HexVertex) :
    (N.occupiedCells (flatTorusProjection n Θ₁ Θ₂ '' triangleRegion v)).card ≤ 49 := by
  apply N.occupiedCells_card_le_of_small_region (by linarith) _
    (flatTorusProjection n Θ₁ Θ₂ (latticePoint v.1))
  rintro z ⟨x, hx, rfl⟩
  have hproj := flatTorusDist_projection_le n Θ₁ Θ₂
    (diagonalEuclideanEquiv x) (diagonalEuclideanEquiv (latticePoint v.1))
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean] at hproj
  exact hproj.trans ((triangleRegion_anchor_dist_le_two v hx).trans hl)

end TiltedIsing.Impl.Lozenge
