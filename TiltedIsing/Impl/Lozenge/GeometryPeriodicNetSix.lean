-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetRegions

/-!
# Six-class periodic support budgets

The six class budgets and the remainder charge of
the proof of Lemma 3.9 [`lem:periodic-unions`], summed without any overlap or
contractibility restriction. These helpers expose the remaining bridge
from source lozenge patterns to their quotient triangle supports.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

/-- Recorded cells for six class supports and their remainder. Each
support uses its connected radius-two anchor-region cover. -/
noncomputable def FlatTorusNet.sixClassCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (V₀ : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact (Finset.univ.biUnion fun i => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))) ∪
    N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V₀)

/-- Fine triangles of the six classes and all owner cells of the
remainder. Labels recover the full cells without any fine bits. -/
noncomputable def FlatTorusNet.sixClassFineTriangles {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (V₀ : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  exact (Finset.univ.biUnion fun i => N.cellUnionTriangles (N.mixedSupportCells (V i))) ∪
    N.cellUnionTriangles (N.supportCells V₀)

/-- The summed occupied-cell budget, conditional only on the triangle
budgets later derived from the source's size-`s` lozenge pattern. This
helper is deliberately distinct from the source-node declaration. -/
theorem FlatTorusNet.sixClassCells_bound_of_triangle_budgets
    {n Θ₁ Θ₂ : ℕ+} {l R δ s : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (hl : 2 ≤ l) (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (hR : 64 * l ≤ R) (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) (hs : 0 ≤ s)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (V : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (V₀ : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hV : ∀ i, V i = quotientTilingClosureSupport n Θ₁ Θ₂ φ
      (flatTorusBallUnion n Θ₁ Θ₂ (centers i : Set _) R))
    (hsize : ∀ i, ((V i).card : ℝ) ≤ 2 * s) (hrem : (V₀.card : ℝ) ≤ 2 * δ * s) :
    l ^ 2 * ((N.sixClassCells V V₀).card : ℝ) ≤ 2000 * s := by
  classical
  have hlpos : 0 < l := by linarith
  have hRpos : 0 < R := by nlinarith
  have hwidth : 10 + 2 * l ≤ R := by nlinarith
  have hclass (i : Fin 6) : l ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ) ≤ 288 * s := by
    have h := N.occupiedClosureAnchorRegion_card_le hlpos hsys φ hφ (centers i) hRpos hwidth
    dsimp only at h
    rw [← hV i] at h
    exact h.trans (by nlinarith [hsize i])
  have hcount : ((N.sixClassCells V V₀).card : ℝ) ≤
      (∑ i, ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ)) +
        49 * V₀.card := by
    have hnat := (Finset.card_union_le
      (Finset.univ.biUnion fun i => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i)))
        (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V₀))).trans
      (Nat.add_le_add Finset.card_biUnion_le (N.occupiedAnchorRegion_remainder_card_le hl V₀))
    exact_mod_cast hnat
  have hsum : (∑ i, l ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ)) ≤ 1728 * s := by
    calc
      _ ≤ ∑ _i : Fin 6, 288 * s := Finset.sum_le_sum fun i _ => hclass i
      _ = _ := by simp; ring
  have hr : l ^ 2 * (49 * V₀.card) ≤ 98 * s := by
    have h₁ := mul_le_mul_of_nonneg_left hrem (by positivity : 0 ≤ 49 * l ^ 2)
    have h₂ := mul_le_mul_of_nonneg_right hδl (mul_nonneg (by norm_num : (0 : ℝ) ≤ 98) hs)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hcount (sq_nonneg l)
  rw [mul_add, Finset.mul_sum] at hmul
  linarith

/-- The summed fine-triangle budget. Both individual estimates are
proved from literal mixed labels and exact owner cells above. -/
theorem FlatTorusNet.sixClassFineTriangles_bound_of_triangle_budgets
    {n Θ₁ Θ₂ : ℕ+} {l R δ s : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (hl : 2 ≤ l) (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂)
    (hR : 64 * l ≤ R) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (V : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (V₀ : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hV : ∀ i, V i = quotientTilingClosureSupport n Θ₁ Θ₂ φ
      (flatTorusBallUnion n Θ₁ Θ₂ (centers i : Set _) R))
    (hsize : ∀ i, ((V i).card : ℝ) ≤ 2 * s) (hrem : (V₀.card : ℝ) ≤ 2 * δ * s) :
    ((N.sixClassFineTriangles V V₀).card : ℝ) ≤
      3000000 * (l / R + δ * l ^ 2) * s := by
  classical
  have hlpos : 0 < l := by linarith
  have hRpos : 0 < R := by nlinarith
  have hwidth : 8 + 2 * l ≤ R / 2 := by nlinarith
  have hclass (i : Fin 6) : ((N.cellUnionTriangles (N.mixedSupportCells (V i))).card : ℝ) ≤
      349920 * (l / R) * s := by
    have h := N.mixedClosureTriangles_ballUnion_card_le hl hsys φ hφ (centers i) hRpos hwidth
    dsimp only at h
    rw [← hV i] at h
    have hm := mul_le_mul_of_nonneg_left (hsize i)
      (show 0 ≤ 174960 * (l / R) by positivity)
    exact h.trans (by nlinarith [hm])
  have hsum : (∑ i, ((N.cellUnionTriangles (N.mixedSupportCells (V i))).card : ℝ)) ≤
      2099520 * (l / R) * s := by
    calc
      _ ≤ ∑ _i : Fin 6, 349920 * (l / R) * s := Finset.sum_le_sum fun i _ => hclass i
      _ = _ := by simp; ring
  have hr := N.remainder_supportCover_card_le (by linarith : 1 ≤ l) V₀
  have hr' : 162 * l ^ 2 * V₀.card ≤ 324 * δ * l ^ 2 * s := by
    nlinarith [mul_le_mul_of_nonneg_left hrem (show 0 ≤ 162 * l ^ 2 by positivity)]
  have hcount : ((N.sixClassFineTriangles V V₀).card : ℝ) ≤
      (∑ i, ((N.cellUnionTriangles (N.mixedSupportCells (V i))).card : ℝ)) +
        ((N.cellUnionTriangles (N.supportCells V₀)).card : ℝ) := by
    exact_mod_cast (Finset.card_union_le
      (Finset.univ.biUnion fun i => N.cellUnionTriangles (N.mixedSupportCells (V i)))
      (N.cellUnionTriangles (N.supportCells V₀))).trans
        (Nat.add_le_add_right Finset.card_biUnion_le _)
  have hnonneg : 0 ≤ (l / R) * s := by positivity
  have hnonneg' : 0 ≤ δ * l ^ 2 * s := by positivity
  nlinarith

end TiltedIsing.Impl.Lozenge
