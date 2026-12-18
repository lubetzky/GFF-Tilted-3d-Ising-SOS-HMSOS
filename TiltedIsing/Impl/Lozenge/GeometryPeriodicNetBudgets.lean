-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetLayers
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetTriangles

/-!
# Continuous-to-discrete periodic net budgets

Source: §3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`].
Cells near both sides of a ball-union boundary contain only a linear
boundary-layer cost of fine triangles. The fixed extra neighborhood
allows the bounded lozenge diameter used in tiling closure.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric
open scoped ENNReal

/-- Iterated open neighborhoods are contained in the neighborhood with
the sum of radii, for the actual flat quotient metric (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem flatTorusThickening_add_subset (n Θ₁ Θ₂ : ℕ+)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (a b : ℝ) :
    flatTorusThickening n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A a) b ⊆
      flatTorusThickening n Θ₁ Θ₂ A (a + b) := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ b z).mp hz
  obtain ⟨y, hy, hxy⟩ := (mem_flatTorusThickening_iff n Θ₁ Θ₂ A a x).mp hx
  apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ A (a + b) z).mpr
  refine ⟨y, hy, ?_⟩
  have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ z)
    (orthonormalTorusEquiv n Θ₁ Θ₂ x) (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  change flatTorusDist n Θ₁ Θ₂ z y ≤
    flatTorusDist n Θ₁ Θ₂ z x + flatTorusDist n Θ₁ Θ₂ x y at htri
  linarith

/-- Occupied cells are monotone in the region; no measurability or
contractibility is required. -/
theorem FlatTorusNet.occupiedCells_mono {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    {A B : Set (FlatDiagonalTorus n Θ₁ Θ₂)} (hAB : A ⊆ B) :
    N.occupiedCells A ⊆ N.occupiedCells B := by
  classical
  intro c hc
  obtain ⟨hcN, x, hxA, hxc⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hcN, x, hAB hxA, hxc⟩

/-- Cells meeting fixed neighborhoods on both sides of a boundary. The
extra width records the bounded tile diameter in §3.1.2 [`sec:fattening`]. -/
noncomputable def FlatTorusNet.transitionCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (b : ℝ) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact N.occupiedCells (flatTorusThickening n Θ₁ Θ₂ A b) ∩
    N.occupiedCells (flatTorusThickening n Θ₁ Θ₂ Aᶜ b)

/-- The half-balls of transition cells fit inside one two-sided layer.
This includes a fixed extra width for passing from balls to lozenges. -/
theorem FlatTorusNet.transition_halfBalls_subset {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (b : ℝ) :
    (⋃ c ∈ N.transitionCells A b, flatTorusBall n Θ₁ Θ₂ c (l / 2)) ⊆
      flatTorusThickening n Θ₁ Θ₂ A (b + 2 * l) \
        flatTorusInnerCore n Θ₁ Θ₂ A (b + 2 * l) := by
  classical
  intro z hz
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
  have hza := N.occupied_halfBalls_subset hl (flatTorusThickening n Θ₁ Θ₂ A b)
    (Set.mem_iUnion₂.mpr ⟨c, (Finset.mem_inter.mp hc).1, hzc⟩)
  have hzc' := N.occupied_halfBalls_subset hl (flatTorusThickening n Θ₁ Θ₂ Aᶜ b)
    (Set.mem_iUnion₂.mpr ⟨c, (Finset.mem_inter.mp hc).2, hzc⟩)
  have hzA := flatTorusThickening_add_subset n Θ₁ Θ₂ A b (2 * l) hza
  have hzC := flatTorusThickening_add_subset n Θ₁ Θ₂ Aᶜ b (2 * l) hzc'
  exact ⟨hzA, fun hzcore => Set.disjoint_left.mp
    (flatTorusInnerCore_disjoint_thickening_compl n Θ₁ Θ₂ A (b + 2 * l)) hzcore hzC⟩

/-- Uniform layer-area budget for transition cells of a genuine finite
ball union, including noncontractible unions (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.transitionCells_ballUnion_area_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R b : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hwidth : b + 2 * l ≤ R / 2) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    (N.transitionCells A b).card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2) ≤
      ENNReal.ofReal (5 * (b + 2 * l) / R) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  have hS : N.transitionCells A b ⊆ N.centers := by
    intro c hc
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).1
  exact (N.halfBalls_area_bound hl hsys _ hS _
    (N.transition_halfBalls_subset hl A b)).trans
      (flatTorusBallUnion_twoSided_boundary n Θ₁ Θ₂ s hR (by positivity) hwidth)

/-- Converting the transition-cell area budget into an exact triangle
budget. This supplies the fine-information charge for cells already
located within fixed width of both sides of the ball-union boundary. -/
theorem FlatTorusNet.transitionTriangles_ballUnion_area_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 1 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) {R b : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hwidth : b + 2 * l ≤ R / 2) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    ENNReal.ofReal (periodicNetAreaConstant *
        ((N.cellUnionTriangles (N.transitionCells A b)).card : ℝ)) ≤
      ENNReal.ofReal (810 * (b + 2 * l) / R) * flatTorusArea n Θ₁ Θ₂ A := by
  classical
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  let P := N.transitionCells A b
  have htri := N.cellUnion_triangles_card_le hl P
  have hbound := N.transitionCells_ballUnion_area_bound (by linarith : 0 < l)
    hsys s hR hb hwidth
  have hd := periodicNetAreaConstant_pos
  calc
    _ ≤ ENNReal.ofReal (periodicNetAreaConstant * (162 * l ^ 2 * P.card)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htri hd.le)
    _ = 162 * (P.card * ENNReal.ofReal (periodicNetAreaConstant * l ^ 2)) := by
      rw [show periodicNetAreaConstant * (162 * l ^ 2 * P.card) =
        162 * ((P.card : ℝ) * (periodicNetAreaConstant * l ^ 2)) by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
      norm_num
    _ ≤ 162 * (ENNReal.ofReal (5 * (b + 2 * l) / R) * flatTorusArea n Θ₁ Θ₂ A) :=
      mul_le_mul_right hbound _
    _ = _ := by
      rw [← mul_assoc, ← show ENNReal.ofReal (162 : ℝ) = 162 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      ring

end TiltedIsing.Impl.Lozenge
