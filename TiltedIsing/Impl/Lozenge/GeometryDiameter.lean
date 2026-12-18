-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryAnimal
public import TiltedIsing.Impl.Lozenge.GeometryEncoding

import Mathlib.Tactic

/-!
# Diameter of a connected support-grid cover

The proof of Proposition 3.6 [`prop:stack-witness`] bounds the diameter by the number of cells in a connected animal,
times the grid side. This uses the parallelogram grid and the Euclidean
metric induced by Υ; no alternate planar lattice is introduced.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Metric SimpleGraph

/-- Centers of corner-neighboring cells are within twice the cell side, in the
source Euclidean metric (the proof of Proposition 3.6 [`prop:stack-witness`]). -/
theorem supportCellCenter_dist_le_of_adj (n : ℕ+) {p q : HexCoord}
    (h : SupportCornerAdj p q) :
    dist (diagonalEuclidean (supportCellCenter n p))
      (diagonalEuclidean (supportCellCenter n q)) ≤ 2 * (n : ℝ) := by
  have h₁ : (p.1 - q.1).natAbs ≤ 1 := by
    exact (le_max_left (p.1 - q.1).natAbs (p.2 - q.2).natAbs).trans_eq h.2
  have h₂ : (p.2 - q.2).natAbs ≤ 1 := by
    exact (le_max_right (p.1 - q.1).natAbs (p.2 - q.2).natAbs).trans_eq h.2
  have hs₁ : (p.1 - q.1) ^ 2 ≤ (1 : ℤ) := by
    simpa using Int.natAbs_le_iff_sq_le.mp (show (p.1 - q.1).natAbs ≤ (1 : ℤ).natAbs by simpa using h₁)
  have hs₂ : (p.2 - q.2) ^ 2 ≤ (1 : ℤ) := by
    simpa using Int.natAbs_le_iff_sq_le.mp (show (p.2 - q.2).natAbs ≤ (1 : ℤ).natAbs by simpa using h₂)
  have hs₁R : ((p.1 : ℝ) - q.1) ^ 2 ≤ 1 := by exact_mod_cast hs₁
  have hs₂R : ((p.2 : ℝ) - q.2) ^ 2 ≤ 1 := by exact_mod_cast hs₂
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hdx : ((supportCellCenter n p).1 - (supportCellCenter n q).1) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hs₁R (sq_nonneg (n : ℝ))
    dsimp [supportCellCenter]
    nlinarith [hm]
  have hdy : ((supportCellCenter n p).2 - (supportCellCenter n q).2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hs₂R (sq_nonneg (n : ℝ))
    dsimp [supportCellCenter]
    nlinarith [hm]
  have hd := diagonalEuclidean_dist_sq (supportCellCenter n p) (supportCellCenter n q)
  dsimp [triangularDistanceSq] at hd
  nlinarith [dist_nonneg (x := diagonalEuclidean (supportCellCenter n p))
    (y := diagonalEuclidean (supportCellCenter n q)),
    sq_nonneg (((supportCellCenter n p).1 - (supportCellCenter n q).1) +
      ((supportCellCenter n p).2 - (supportCellCenter n q).2))]

/-- Euclidean endpoint distance is bounded by twice the side times the number of
corner steps in a cell walk, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem supportCellCenter_dist_le_walk (n : ℕ+) {p q : HexCoord}
    (w : supportCornerGraph.Walk p q) :
    dist (diagonalEuclidean (supportCellCenter n p))
      (diagonalEuclidean (supportCellCenter n q)) ≤ 2 * (n : ℝ) * w.length := by
  induction w with
  | nil => simp
  | @cons p r q h w ih =>
    have hh := supportCellCenter_dist_le_of_adj n h
    have ht := dist_triangle (diagonalEuclidean (supportCellCenter n p))
      (diagonalEuclidean (supportCellCenter n r))
      (diagonalEuclidean (supportCellCenter n q))
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Any two centers in a connected finite animal are within `2 n (|P|-1)`,
using a simple path inside the animal, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem supportCellCenter_dist_le_card (n : ℕ+) (P : Finset HexCoord)
    (hconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected)
    {p q : HexCoord} (hp : p ∈ P) (hq : q ∈ P) :
    dist (diagonalEuclidean (supportCellCenter n p))
      (diagonalEuclidean (supportCellCenter n q)) ≤ 2 * (n : ℝ) * (P.card - 1 : ℕ) := by
  classical
  letI : Fintype ↥(P : Set HexCoord) := Fintype.ofFinset P (by intro p; rfl)
  obtain ⟨w, hw⟩ := hconn.exists_isPath ⟨p, hp⟩ ⟨q, hq⟩
  have hlen : w.length ≤ P.card - 1 := by
    have hlt := hw.length_lt
    have hc : Fintype.card ↥(P : Set HexCoord) = P.card := by
      exact Fintype.card_ofFinset P (by intro p; rfl)
    rw [hc] at hlt
    omega
  have hd := supportCellCenter_dist_le_walk n (w.map (SimpleGraph.Embedding.induce _).toHom)
  simp only [SimpleGraph.Walk.length_map] at hd
  apply hd.trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) (by positivity)

/-- Every pair of points in triangles owned by a connected animal is within
`10 n |P|`. This is the connected-grid diameter argument of the proof of Proposition 3.6 [`prop:stack-witness`],
including the within-cell errors without an extra additive term. -/
theorem connectedSupportGrid_pair_dist_le (n : ℕ+) (P : Finset HexCoord)
    (hconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected)
    (v w : HexVertex) (hv : supportCell n v ∈ P) (hw : supportCell n w ∈ P)
    {x y : DiagonalPoint} (hx : x ∈ triangleRegion v) (hy : y ∈ triangleRegion w) :
    dist (diagonalEuclidean x) (diagonalEuclidean y) ≤ 10 * (n : ℝ) * P.card := by
  have hp := supportCellCenter_dist_le_card n P hconn hv hw
  have hx' := supportCellCenter_triangle_dist_lt n v hx
  have hy' := supportCellCenter_triangle_dist_lt n w hy
  have ht₁ := dist_triangle (diagonalEuclidean x)
    (diagonalEuclidean (supportCellCenter n (supportCell n v))) (diagonalEuclidean y)
  have ht₂ := dist_triangle (diagonalEuclidean (supportCellCenter n (supportCell n v)))
    (diagonalEuclidean (supportCellCenter n (supportCell n w))) (diagonalEuclidean y)
  have hP : 1 ≤ P.card := Finset.card_pos.mpr ⟨_, hv⟩
  have hminus : ((P.card - 1 : ℕ) : ℝ) + 1 = P.card := by
    exact_mod_cast Nat.sub_add_cancel hP
  have hxt : dist (diagonalEuclidean x)
      (diagonalEuclidean (supportCellCenter n (supportCell n v))) < 4 * (n : ℝ) := by
    simpa only [_root_.dist_comm] using hx'
  have hPReal : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (P.card : ℝ) - 1 by linarith)]

/-- Every point covered by a finite pattern lies in one of its actual elementary
triangles; this connects the geometric region to its recorded support, §3.1.2 [`sec:fattening`]. -/
theorem mem_coveredRegion_triangleSupport (W : Finset (HexVertex × HexVertex))
    {x : DiagonalPoint} (hx : x ∈ coveredRegion (W : Set _)) :
    ∃ v ∈ triangleSupport W, x ∈ triangleRegion v := by
  obtain ⟨e, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨he, hx⟩ := Set.mem_iUnion.mp hx
  rcases hx with hx | hx
  · exact ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hx⟩
  · exact ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hx⟩

/-- The diameter of an actual connected lozenge pattern is bounded by its occupied
cell count times the grid side, the proof of Proposition 3.6 [`prop:stack-witness`]. The orthonormal chart ensures this
is the Euclidean diameter of the source region. -/
theorem coveredRegion_diam_le_supportCells (n : ℕ+)
    (W : Finset (HexVertex × HexVertex))
    (hconn : (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected) :
    Metric.diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤
      10 * (n : ℝ) * (supportCells n (triangleSupport W)).card := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨v, hv, hx⟩ := mem_coveredRegion_triangleSupport W hx
  obtain ⟨w, hw, hy⟩ := mem_coveredRegion_triangleSupport W hy
  exact connectedSupportGrid_pair_dist_le n _
    (supportCells_connected_of_triangleSupportConnected n _ hconn) v w
    (Finset.mem_image.mpr ⟨v, hv, rfl⟩) (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hx hy

/-- A connected six-union witness with a remainder of size `δ|W|` has diameter
at most `C|W|/R` when `δR² ≤ 1`, the proof of Proposition 3.6 [`prop:stack-witness`]. This conditional geometric
helper applies to any six-union decomposition, so it does not require a long-row
existence premise or an additive diameter error. -/
theorem coveredRegion_diam_le_of_sixUnions {R δ : ℝ} (hR : 2 ≤ R)
    (hδ : 0 ≤ δ) (hδR : δ * R ^ 2 ≤ 1)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Set GeometryPlane)
    (W T₀ : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hW : W = (Finset.univ.biUnion U) ∪ T₀)
    (hconn : (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected)
    (hU : ∀ i, (U i : Set _) =
      tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (hrem : (T₀.card : ℝ) ≤ δ * W.card) :
    Metric.diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤
      125839360 * (W.card : ℝ) / R := by
  have hRpos : 0 < R := by linarith
  by_cases hlarge : 256 ≤ R
  · let l : ℝ := R / 128
    have hl : 2 ≤ l := by dsimp [l]; linarith
    have hfloor : 0 < ⌊l⌋₊ := Nat.floor_pos.mpr (by linarith)
    let n : ℕ+ := ⟨⌊l⌋₊, hfloor⟩
    have hn : (n : ℕ) = ⌊l⌋₊ := rfl
    have hnl : (n : ℝ) ≤ l := Nat.floor_le (by linarith)
    have hR64 : 64 * l ≤ R := by dsimp [l]; linarith
    have hδl : δ * l ^ 2 ≤ 1 := by
      have hlR : 0 ≤ l ∧ l ≤ R := by dsimp [l]; constructor <;> linarith
      have hsq : l ^ 2 ≤ R ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hsq hδ).trans hδR
    have hUW : ∀ i, U i ⊆ W := by
      intro i e he
      rw [hW]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
    have hb := (sixUnions_supportBudgets_floor n hl hn hR64 hδ hδl
      φ hφ centers W T₀ U hU hUW hrem).1
    have hd := coveredRegion_diam_le_supportCells n W hconn
    rw [← sixClassSupportCells_eq_supportCells_of_union n W U T₀ hW] at hd
    calc
      _ ≤ 10 * (n : ℝ) * (sixClassSupportCells n U T₀).card := hd
      _ ≤ 10 * l * (98312 * (W.card : ℝ) / l ^ 2) := by gcongr
      _ = 125839360 * (W.card : ℝ) / R := by
        dsimp [l]
        field_simp
        <;> ring
  · have hd := coveredRegion_diam_le_supportCells 1 W hconn
    have hc : (supportCells 1 (triangleSupport W)).card ≤ 2 * W.card :=
      (card_supportCells_le 1 _).trans (card_triangleSupport_le W)
    have hcR : ((supportCells 1 (triangleSupport W)).card : ℝ) ≤ 2 * W.card := by
      exact_mod_cast hc
    have hsmall : R < 256 := lt_of_not_ge hlarge
    have hsimple : Metric.diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤
        20 * W.card := by norm_num at hd; linarith
    apply hsimple.trans
    apply (le_div_iff₀ hRpos).mpr
    have hs : 0 ≤ (W.card : ℝ) := Nat.cast_nonneg _
    nlinarith

end TiltedIsing.Impl.Lozenge
