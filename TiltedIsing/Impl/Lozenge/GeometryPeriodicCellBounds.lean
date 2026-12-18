-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicDiameter

/-!
# Net cells at the witness radius

The proof of Proposition 3.10 [`prop:periodic-witness`] uses the periodic net at scale R itself. The outer
boundary estimate is quadratic for neighborhoods comparable to R,
so a fixed larger coefficient replaces the small-width estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

/-- Cells meeting a radius-R ball closure at net scale R. The estimate
allows the full width 10+2R, as required by the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem FlatTorusNet.occupiedClosureAnchorRegion_radius_card_le
    {n Θ₁ Θ₂ : ℕ+} {R : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ R) (hR : 2 ≤ R)
    (hsys : R ≤ flatTorusSystole n Θ₁ Θ₂)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (s : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) :
    let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
    let V := quotientTilingClosureSupport n Θ₁ Θ₂ φ A
    R ^ 2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V)).card : ℝ) ≤
      2304 * V.card := by
  classical
  have hRpos : 0 < R := by linarith
  dsimp only
  let A := flatTorusBallUnion n Θ₁ Θ₂ (s : Set _) R
  let V := quotientTilingClosureSupport n Θ₁ Θ₂ φ A
  let W := quotientAnchorRegion n Θ₁ Θ₂ V
  let P := N.occupiedCells W
  have hP : P ⊆ N.centers := Finset.filter_subset _ _
  have hWA := quotientClosure_anchorRegion_subset_thickening n Θ₁ Θ₂ φ hφ A
  have hsub : (⋃ c ∈ P, flatTorusBall n Θ₁ Θ₂ c (R / 2)) ⊆
      flatTorusThickening n Θ₁ Θ₂ A (10 + 2 * R) := by
    intro z hz
    have hzW := N.occupied_halfBalls_subset hRpos W hz
    obtain ⟨x, hx, hzx⟩ := (mem_flatTorusThickening_iff n Θ₁ Θ₂ W (2 * R) z).mp hzW
    have hnear : z ∈ flatTorusThickening n Θ₁ Θ₂ (flatTorusThickening n Θ₁ Θ₂ A 10) (2 * R) :=
      (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ (2 * R) z).mpr ⟨x, hWA hx, hzx⟩
    exact flatTorusThickening_add_subset n Θ₁ Θ₂ A 10 (2 * R) hnear
  have hp := N.halfBalls_area_bound hRpos hsys P hP _ hsub
  have hb := flatTorusBallUnion_outer_boundary n Θ₁ Θ₂ s hRpos
    (by positivity : 0 ≤ 10 + 2 * R)
  have hq0 : 0 ≤ (10 + 2 * R) / R := by positivity
  have hq1 : (10 + 2 * R) / R ≤ 7 := (div_le_iff₀ hRpos).mpr (by linarith)
  have hcoef : ENNReal.ofReal ((1 + (10 + 2 * R) / R) ^ 2) ≤ 64 := by
    rw [← show ENNReal.ofReal (64 : ℝ) = 64 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hA : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_flatTorusBall n Θ₁ Θ₂ _ R
  have ha := quotientClosure_area_le_support_card_real n Θ₁ Θ₂ φ hφ hA
  have hd := periodicNetAreaConstant_pos
  have he : 64 * ENNReal.ofReal (36 * periodicNetAreaConstant * (V.card : ℝ)) =
      ENNReal.ofReal (2304 * periodicNetAreaConstant * (V.card : ℝ)) := by
    rw [← show ENNReal.ofReal (64 : ℝ) = 64 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hp' : P.card * ENNReal.ofReal (periodicNetAreaConstant * R ^ 2) ≤
      ENNReal.ofReal (2304 * periodicNetAreaConstant * (V.card : ℝ)) := by
    calc
      _ ≤ _ := hp.trans hb
      _ ≤ 64 * flatTorusArea n Θ₁ Θ₂ A := mul_le_mul_left hcoef _
      _ ≤ 64 * ENNReal.ofReal (36 * periodicNetAreaConstant * (V.card : ℝ)) :=
        mul_le_mul_right ha _
      _ = _ := he
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ periodicNetAreaConstant * R ^ 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2304 * periodicNetAreaConstant * (V.card : ℝ))] at hr
  change R ^ 2 * (P.card : ℝ) ≤ 2304 * V.card
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith [hr]


/-- Count of all cells meeting the source presentation, including its
unrestricted remainder (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicSixUnionPresentation.radius_cells_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (N : FlatTorusNet n Θ₁ Θ₂ R) (hR : 2 ≤ R)
    (hsys : R ≤ flatTorusSystole n Θ₁ Θ₂) :
    R ^ 2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport p.tiles))).card : ℝ) ≤
      27648 * s + 98 * δ * R ^ 2 * s := by
  classical
  let V := fun i => TorusPatterns.lozengePatternSupport (p.classes i)
  let E := TorusPatterns.lozengePatternSupport p.remainder
  have hsize := p.support_budgets
  have hclass (i : Fin 6) : R ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ) ≤ 2304 * (V i).card := by
    have hc := N.occupiedClosureAnchorRegion_radius_card_le hR hsys p.tiling p.perfect (p.centers i)
    dsimp only at hc
    rw [← p.closure_eq i] at hc
    exact hc
  have hcount : ((N.sixClassCells V E).card : ℝ) ≤
      (∑ i, ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ)) + 49 * E.card := by
    have hh := (Finset.card_union_le
      (Finset.univ.biUnion fun i => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i)))
        (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ E))).trans
      (Nat.add_le_add Finset.card_biUnion_le (N.occupiedAnchorRegion_remainder_card_le hR E))
    exact_mod_cast hh
  have hsum : (∑ i, R ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ)) ≤ 27648 * s := by
    calc
      _ ≤ ∑ i : Fin 6, 2304 * ((V i).card : ℝ) := Finset.sum_le_sum fun i _ => hclass i
      _ = 2304 * ∑ i : Fin 6, ((V i).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by have hh := hsize.1; change (∑ i, ((V i).card : ℝ)) ≤ _ at hh; linarith
  have hE : (E.card : ℝ) ≤ 2 * δ * s := hsize.2
  have hr := mul_le_mul_of_nonneg_left hE (show 0 ≤ 49 * R ^ 2 by positivity)
  have hh := mul_le_mul_of_nonneg_left hcount (sq_nonneg R)
  rw [mul_add, Finset.mul_sum] at hh
  rw [N.sixClassCells_eq_unionRegion, ← periodicSixUnionSupports_union, ← p.union_eq] at hh
  exact hh.trans (by nlinarith)

/-- Connected cell adjacency controls every covered point pair, at the
same scale R (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicSixUnionPresentation.radius_cells_pair_dist_bound
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (N : FlatTorusNet n Θ₁ Θ₂ R) (hR : 2 ≤ R)
    {x y : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ periodicCoveredSupportRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles))
    (hy : y ∈ periodicCoveredSupportRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles)) :
    flatTorusDist n Θ₁ Θ₂ x y ≤ 2 * R *
      (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.tiles))).card := by
  have hsub := periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂
    (TorusPatterns.lozengePatternSupport p.tiles)
  exact N.pair_dist_le_occupiedCells (by linarith) _
    (quotientAnchorRegion_connected n Θ₁ Θ₂ _ p.connected) (hsub hx) (hsub hy)

end TiltedIsing.Impl.Lozenge
