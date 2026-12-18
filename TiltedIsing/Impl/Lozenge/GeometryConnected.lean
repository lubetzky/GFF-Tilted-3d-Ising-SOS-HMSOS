-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryProximity

/-!
# Connectivity of geometric tiling closures

The elementary triangles and their edge adjacency are the honeycomb.
The local triangle star and the open-core argument supply the connectivity step
used in the proof of Proposition 3.6 [`prop:stack-witness`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set MeasureTheory Metric SimpleGraph

/-- Coordinate membership in the closed elementary triangle (§2 [`sec:tetris`]). -/
theorem mem_triangleRegion_iff (v : HexVertex) (x : DiagonalPoint) :
    x ∈ triangleRegion v ↔
      (v.1.1 : ℝ) ≤ x.1 ∧ x.1 ≤ v.1.1 + 1 ∧
      (v.1.2 : ℝ) ≤ x.2 ∧ x.2 ≤ v.1.2 + 1 ∧
      (if v.2 then x.2 - v.1.2 ≤ x.1 - v.1.1
        else x.1 - v.1.1 ≤ x.2 - v.1.2) := by
  constructor
  · intro hx
    have hb := triangleRegion_subset_square v hx
    have hd : x ∈ {z : DiagonalPoint | if v.2 then
        z.2 - v.1.2 ≤ z.1 - v.1.1 else z.1 - v.1.1 ≤ z.2 - v.1.2} := by
      apply convexHull_min (s := {latticePoint v.1,
        latticePoint v.1 + (if v.2 then (1, 0) else (0, 1)),
        latticePoint v.1 + (1, 1)}) ?_ ?_ hx
      · intro z hz
        rcases hz with rfl | rfl | rfl <;>
          cases h : v.2 <;> simp [h, latticePoint] <;> linarith
      · cases h : v.2 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
        · intro y hy z hz a b ha hb hab
          dsimp at hy hz ⊢
          nlinarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb,
            congrArg (fun t : ℝ => t * (v.1.1 : ℝ)) hab,
            congrArg (fun t : ℝ => t * (v.1.2 : ℝ)) hab]
        · intro y hy z hz a b ha hb hab
          dsimp at hy hz ⊢
          nlinarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb,
            congrArg (fun t : ℝ => t * (v.1.1 : ℝ)) hab,
            congrArg (fun t : ℝ => t * (v.1.2 : ℝ)) hab]
    exact ⟨hb.1.1, hb.2.1, hb.1.2, hb.2.2, hd⟩
  · rintro ⟨hx₀, hx₁, hy₀, hy₁, hd⟩
    have heq : latticePoint v.1 + (x.1 - v.1.1, x.2 - v.1.2) = x := by
      ext <;> simp [latticePoint]
    cases h : v.2
    · have hv : v = whiteVertex v.1 := Prod.ext rfl h
      rw [hv]
      exact heq ▸ mem_whiteTriangle v.1 (x.1 - v.1.1) (x.2 - v.1.2)
        (by linarith) (by simpa [h] using hd) (by linarith)
    · have hv : v = blackVertex v.1 := Prod.ext rfl h
      rw [hv]
      exact heq ▸ mem_blackTriangle v.1 (x.1 - v.1.1) (x.2 - v.1.2)
        (by linarith) (by simpa [h] using hd) (by linarith)

/-- The closed elementary triangles are compact, hence closed (§2 [`sec:tetris`]). -/
theorem isCompact_triangleRegion (v : HexVertex) : IsCompact (triangleRegion v) :=
  (Set.toFinite _).isCompact_convexHull ℝ

/-- A triangle meeting an open set has positive intersection area. This rules out
boundary-only additions when constructing the tube support (the proof of Proposition 3.6 [`prop:stack-witness`]). -/
theorem diagonalArea_triangleRegion_inter_pos {A : Set DiagonalPoint} (hA : IsOpen A)
    {v : HexVertex} {x : DiagonalPoint} (hx : x ∈ triangleRegion v) (hxA : x ∈ A) :
    0 < diagonalArea (triangleRegion v ∩ A) := by
  have hc : Convex ℝ (triangleRegion v) := convex_convexHull ℝ _
  have hvol : 0 < volume (triangleRegion v) := by
    have h := diagonalArea_triangleRegion_pos v
    exact (ENNReal.mul_pos_iff.mp h).2
  have hint : (interior (triangleRegion v)).Nonempty := by
    by_contra hn
    have hspan : affineSpan ℝ (triangleRegion v) ≠ ⊤ := by
      exact fun hs => hn (hc.interior_nonempty_iff_affineSpan_eq_top.mpr hs)
    have hz := Measure.addHaar_affineSubspace volume (affineSpan ℝ (triangleRegion v)) hspan
    exact (ne_of_gt hvol) (measure_mono_null (subset_affineSpan ℝ _) hz)
  have hcl := hc.closure_interior_eq_closure_of_nonempty_interior hint
  have hxcl : x ∈ closure (interior (triangleRegion v)) := by
    rw [hcl]
    exact subset_closure hx
  obtain ⟨y, hyA, hy⟩ := (mem_closure_iff_nhds.mp hxcl) A (hA.mem_nhds hxA)
  have hp : 0 < volume (interior (triangleRegion v) ∩ A) :=
    (isOpen_interior.inter hA).measure_pos volume ⟨y, hy, hyA⟩
  unfold diagonalArea
  apply ENNReal.mul_pos_iff.mpr
  exact ⟨by positivity, hp.trans_le (measure_mono (inter_subset_inter_left A interior_subset))⟩

/-- The six triangles around a lattice vertex, in cyclic order, §2 [`sec:tetris`].
This only enumerates vertices of the existing honeycomb. -/
def triangleStarVertex (p : HexCoord) : Fin 6 → HexVertex :=
  ![blackVertex p, whiteVertex p, blackVertex (p - (1, 0)),
    whiteVertex (p - (1, 1)), blackVertex (p - (1, 1)), whiteVertex (p - (0, 1))]

/-- A triangle containing a point is in the six-triangle star at the point's
coordinate floor (§2 [`sec:tetris`]). -/
theorem mem_triangleRegion_star {x : DiagonalPoint} {v : HexVertex}
    (hx : x ∈ triangleRegion v) :
    ∃ i : Fin 6, v = triangleStarVertex (⌊x.1⌋, ⌊x.2⌋) i := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hd⟩ := (mem_triangleRegion_iff v x).mp hx
  have hxf := Int.floor_le x.1
  have hyf := Int.floor_le x.2
  have hxf' := Int.lt_floor_add_one x.1
  have hyf' := Int.lt_floor_add_one x.2
  have hxlo : ⌊x.1⌋ - 1 ≤ v.1.1 := by
    have : (⌊x.1⌋ : ℝ) - 1 ≤ v.1.1 := by linarith
    exact_mod_cast this
  have hxhi : v.1.1 ≤ ⌊x.1⌋ := Int.le_floor.mpr hx₀
  have hylo : ⌊x.2⌋ - 1 ≤ v.1.2 := by
    have : (⌊x.2⌋ : ℝ) - 1 ≤ v.1.2 := by linarith
    exact_mod_cast this
  have hyhi : v.1.2 ≤ ⌊x.2⌋ := Int.le_floor.mpr hy₀
  have hxcase : v.1.1 = ⌊x.1⌋ ∨ v.1.1 = ⌊x.1⌋ - 1 := by omega
  have hycase : v.1.2 = ⌊x.2⌋ ∨ v.1.2 = ⌊x.2⌋ - 1 := by omega
  rcases v with ⟨⟨a, b⟩, c⟩
  rcases hxcase with rfl | rfl <;> rcases hycase with rfl | rfl <;> cases c <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_one] at hd hx₁ hy₁
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨5, by simp [triangleStarVertex, whiteVertex]⟩
  · exfalso; change _ - _ ≤ _ - _ at hd; linarith
  · exfalso; change _ - _ ≤ _ - _ at hd; linarith
  · exact ⟨2, by simp [triangleStarVertex, blackVertex]⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

/-- The six star entries are cyclically edge-adjacent in the honeycomb. -/
theorem triangleStarVertex_adj (p : HexCoord) (i : Fin 6) :
    honeycomb.Adj (triangleStarVertex p i) (triangleStarVertex p (i + 1)) := by
  fin_cases i
  · apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨2, ?_⟩
    ext <;> simp [triangleStarVertex, honeycombNeighborCoord, blackVertex, whiteVertex]
  · apply SimpleGraph.Adj.symm
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [triangleStarVertex, honeycombNeighborCoord, blackVertex, whiteVertex]
  · apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨0, ?_⟩
    ext <;> simp [triangleStarVertex, honeycombNeighborCoord, blackVertex, whiteVertex]
  · apply SimpleGraph.Adj.symm
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨2, ?_⟩
    ext <;> simp [triangleStarVertex, honeycombNeighborCoord, blackVertex, whiteVertex]
  · apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [triangleStarVertex, honeycombNeighborCoord, blackVertex, whiteVertex]
  · apply SimpleGraph.Adj.symm
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨0, ?_⟩
    ext <;> simp [triangleStarVertex, honeycombNeighborCoord, blackVertex, whiteVertex]

/-- All triangles containing a point form a connected honeycomb star. At a
lattice vertex this is the six-cycle; along an edge it is the adjacent pair.
This is the local geometric step behind the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem triangleStar_connected (x : DiagonalPoint) :
    (honeycomb.induce {v | x ∈ triangleRegion v}).Connected := by
  classical
  let p : HexCoord := (⌊x.1⌋, ⌊x.2⌋)
  let S : Fin 6 → HexVertex := triangleStarVertex p
  let M : Fin 6 → Prop := fun i => x ∈ triangleRegion (S i)
  have hxf := Int.floor_le x.1
  have hyf := Int.floor_le x.2
  have hxf' := Int.lt_floor_add_one x.1
  have hyf' := Int.lt_floor_add_one x.2
  have hm (i : Fin 6) : M i ↔
      (p.1 : ℝ) ≤ x.1 ∧ x.1 ≤ (p.1 : ℝ) + 1 ∧
      (p.2 : ℝ) ≤ x.2 ∧ x.2 ≤ (p.2 : ℝ) + 1 ∧
      (if i = 0 then x.2 - p.2 ≤ x.1 - p.1 else
       if i = 1 then x.1 - p.1 ≤ x.2 - p.2 else
       if i = 2 then x.1 = p.1 else
       if i = 5 then x.2 = p.2 else x.1 = p.1 ∧ x.2 = p.2) := by
    fin_cases i <;>
      norm_num [M, S, triangleStarVertex, mem_triangleRegion_iff, blackVertex, whiteVertex,
        p] <;>
      (try dsimp only [Int.fract] at *) <;> grind
  let G := honeycomb.induce {v | x ∈ triangleRegion v}
  let V (i : Fin 6) (hi : M i) : {v | x ∈ triangleRegion v} := ⟨S i, hi⟩
  have step (i : Fin 6) (hi : M i) (hj : M (i + 1)) :
      G.Reachable (V i hi) (V (i + 1) hj) :=
    SimpleGraph.Adj.reachable (triangleStarVertex_adj p i)
  have hbase : (p.1 : ℝ) ≤ x.1 ∧ x.1 ≤ (p.1 : ℝ) + 1 ∧
      (p.2 : ℝ) ≤ x.2 ∧ x.2 ≤ (p.2 : ℝ) + 1 :=
    ⟨hxf, hxf'.le, hyf, hyf'.le⟩
  have h01 : M 0 ∨ M 1 := by
    rcases le_total (x.2 - (p.2 : ℝ)) (x.1 - (p.1 : ℝ)) with h | h
    · exact Or.inl ((hm 0).mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, by simpa using h⟩)
    · exact Or.inr ((hm 1).mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, by simpa using h⟩)
  have reach0 (h0 : M 0) (i : Fin 6) (hi : M i) : G.Reachable (V i hi) (V 0 h0) := by
    have hmi := (hm i).mp hi
    have hm0 := (hm 0).mp h0
    fin_cases i
    · exact .refl _
    · exact (step 0 h0 hi).symm
    · have h1 : M 1 := (hm 1).mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, by
        norm_num at hmi ⊢
        have hxzero := hmi.2.2.2.2
        dsimp only [p] at hxzero ⊢
        linarith⟩
      exact (step 1 h1 hi).symm.trans (step 0 h0 h1).symm
    · have h4 : M 4 := (hm 4).mpr (by simpa using hmi)
      have h5 : M 5 := (hm 5).mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, by
        simpa using hmi.2.2.2.2.2⟩
      exact (step 3 hi h4).trans ((step 4 h4 h5).trans (step 5 h5 h0))
    · have h5 : M 5 := (hm 5).mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, by
        simpa using hmi.2.2.2.2.2⟩
      exact (step 4 hi h5).trans (step 5 h5 h0)
    · exact step 5 hi h0
  rcases h01 with h0 | h1
  · apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨V 0 h0, ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨i, rfl⟩ := mem_triangleRegion_star hv
    exact (reach0 h0 i hv).symm
  · by_cases h0 : M 0
    · apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨V 0 h0, ?_⟩
      rintro ⟨v, hv⟩
      obtain ⟨i, rfl⟩ := mem_triangleRegion_star hv
      exact (reach0 h0 i hv).symm
    · apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨V 1 h1, ?_⟩
      rintro ⟨v, hv⟩
      obtain ⟨i, rfl⟩ := mem_triangleRegion_star hv
      have hmi := (hm i).mp hv
      have hn0 := (hm 0).not.mp h0
      have hstrict : x.1 - (p.1 : ℝ) < x.2 - (p.2 : ℝ) := by
        by_contra hn
        exact h0 ((hm 0).mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, by simpa using le_of_not_gt hn⟩)
      fin_cases i
      · exact (h0 hv).elim
      · exact .refl _
      · exact step 1 h1 hv
      · exfalso; simp at hmi; linarith [hmi.2.2.2.2.1, hmi.2.2.2.2.2]
      · exfalso; simp at hmi; linarith [hmi.2.2.2.2.1, hmi.2.2.2.2.2]
      · exfalso; simp at hmi; linarith [hmi.2.2.2.2]

end TiltedIsing.Impl.Lozenge
