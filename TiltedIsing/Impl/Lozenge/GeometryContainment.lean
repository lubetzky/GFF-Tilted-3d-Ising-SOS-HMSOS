-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTube

/-!
# Containment of rows in their tubes

The positive-area convention in the tiling closure needs a geometric proof that a
row is contained in its own radius-R tube (the proof of Proposition 3.6 [`prop:stack-witness`]). A fixed rectangle in the
black elementary triangle supplies positive area. No second lozenge carrier is used.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Set

/-- Barycentric membership in the black elementary triangle, §2 [`sec:tetris`]. -/
theorem mem_blackTriangle (p : HexCoord) (u v : ℝ) (hv : 0 ≤ v)
    (hvu : v ≤ u) (hu : u ≤ 1) :
    latticePoint p + (u, v) ∈ triangleRegion (blackVertex p) := by
  let w : Fin 3 → ℝ := ![1 - u, u - v, v]
  let z : Fin 3 → DiagonalPoint :=
    ![latticePoint p, latticePoint p + (1, 0), latticePoint p + (1, 1)]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w] <;> linarith
  have hs : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      z i ∈ convexHull ℝ {latticePoint p, latticePoint p + (1, 0), latticePoint p + (1, 1)} := by
    intro i _
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [z]
  have h := (convex_convexHull ℝ _).sum_mem hw hs hz
  have heq : ∑ i : Fin 3, w i • z i = latticePoint p + (u, v) := by
    ext <;> simp [w, z, Fin.sum_univ_succ, smul_eq_mul] <;> ring
  rw [heq] at h
  simpa only [triangleRegion, blackVertex, Bool.true_eq, ↓reduceIte] using h

/-- Every black elementary triangle has positive diagonal-plane area. -/
theorem diagonalArea_blackTriangle_pos (p : HexCoord) :
    0 < diagonalArea (triangleRegion (blackVertex p)) := by
  let Q : Set DiagonalPoint :=
    Set.Icc ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 4)
      ((p.1 : ℝ) + 3 / 4, (p.2 : ℝ) + 1 / 2)
  have hsub : Q ⊆ triangleRegion (blackVertex p) := by
    intro x hx
    have hx' : ((p.1 : ℝ) + 1 / 2 ≤ x.1 ∧ (p.2 : ℝ) + 1 / 4 ≤ x.2) ∧
        (x.1 ≤ (p.1 : ℝ) + 3 / 4 ∧ x.2 ≤ (p.2 : ℝ) + 1 / 2) := hx
    have h := mem_blackTriangle p (x.1 - p.1) (x.2 - p.2)
      (by linarith [hx'.1.2]) (by linarith [hx'.1.1, hx'.2.2]) (by linarith [hx'.2.1])
    simpa [latticePoint] using h
  have hQ : 0 < volume Q := by
    dsimp [Q]
    rw [Set.Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc, ENNReal.mul_pos_iff, ENNReal.ofReal_pos]
    constructor <;> linarith
  have hcoeff : 0 < ENNReal.ofReal (1 / Real.sqrt 3) := by positivity
  exact (ENNReal.mul_pos_iff.mpr ⟨hcoeff, hQ⟩).trans_le (by unfold diagonalArea; gcongr)

/-- A radius at least two covers the entire black triangle of a lozenge when
centered at that lozenge's actual center, Lemma 3.3 [`lem:straight-tube`]. -/
theorem blackTriangle_subset_centerBall (p : HexCoord) (i : Fin 3) {R : ℝ} (hR : 2 ≤ R) :
    triangleRegion (blackVertex p) ⊆
      triangularBall (lozengeCenter (blackVertex p, whiteVertex (honeycombNeighborCoord p i))) R := by
  intro x hx
  have hb := triangleRegion_subset_square (blackVertex p) hx
  change ((p.1 : ℝ) ≤ x.1 ∧ (p.2 : ℝ) ≤ x.2) ∧
    (x.1 ≤ (p.1 : ℝ) + 1 ∧ x.2 ≤ (p.2 : ℝ) + 1) at hb
  constructor
  · linarith
  · have hc : |x.1 - (lozengeCenter (blackVertex p,
        whiteVertex (honeycombNeighborCoord p i))).1| ≤ 1 ∧
        |x.2 - (lozengeCenter (blackVertex p,
        whiteVertex (honeycombNeighborCoord p i))).2| ≤ 1 := by
      fin_cases i <;>
        simp [lozengeCenter, triangleCenter, latticePoint, blackVertex, whiteVertex,
          honeycombNeighborCoord, smul_eq_mul] <;>
        constructor <;> apply abs_le.mpr <;> constructor <;>
        linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2]
    generalize lozengeCenter (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) = c at *
    have hx2 : (x.1 - c.1) ^ 2 ≤ 1 := by nlinarith [sq_abs (x.1 - c.1), abs_nonneg (x.1 - c.1)]
    have hy2 : (x.2 - c.2) ^ 2 ≤ 1 := by nlinarith [sq_abs (x.2 - c.2), abs_nonneg (x.2 - c.2)]
    dsimp [triangularDistanceSq]
    nlinarith [sq_nonneg (x.1 - c.1 + (x.2 - c.2))]

/-- Every tile of a row is in its tiling tube, the proof of Proposition 3.6 [`prop:stack-witness`]. Positive intersection
area is supplied by its black triangle; boundary-only contact is not used. -/
theorem StraightRow.tiles_subset_straightTube (J : StraightRow)
    (φ : Set (HexVertex × HexVertex)) (hJ : (J.tiles : Set _) ⊆ φ)
    {R : ℝ} (hR : 2 ≤ R) : (J.tiles : Set _) ⊆ straightTube φ J R := by
  intro e he
  refine ⟨hJ he, ?_⟩
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
  let p := J.start + n • rowStep J.orientation J.direction
  have hsub : triangleRegion (blackVertex p) ⊆ lozengeRegion (J.tile n) ∩ rowBallUnion J R := by
    intro x hx
    refine ⟨Or.inl hx, ?_⟩
    change x ∈ triangularBallUnion (lozengeCenter '' (J.tiles : Set _)) R
    simp only [triangularBallUnion]
    refine ⟨lozengeCenter (J.tile n), ⟨J.tile n, ?_, rfl⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
    · exact blackTriangle_subset_centerBall p J.orientation hR hx
  exact (diagonalArea_blackTriangle_pos p).trans_le (by unfold diagonalArea; gcongr)

end TiltedIsing.Impl.Lozenge
