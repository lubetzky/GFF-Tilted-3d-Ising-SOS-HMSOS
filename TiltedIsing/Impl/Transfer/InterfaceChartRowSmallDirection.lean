-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartRowClasses
public import TiltedIsing.Impl.Interface.InterfaceThirdStageTools

/-! # Direction of short projected rows -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance chartSmallDirectionTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Short rows with the same periodic tiles have the same direction. -/
theorem shortProjectedRows_direction_eq {n a b : ℕ+} (K L : StraightRow)
    (hk : 2 ≤ K.length) (hs : 2 * ((L.length : ℤ) + 1) < (n : ℕ))
    (he : K.tiles.image (projectPeriodicTile n a b) =
      L.tiles.image (projectPeriodicTile n a b)) : K.direction = L.direction := by
  have hm (i : ℕ) (hi : i < K.length) :
      ∃ j < L.length, projectPeriodicTile n a b (K.tile i) =
        projectPeriodicTile n a b (L.tile j) := by
    have h : projectPeriodicTile n a b (K.tile i) ∈
        L.tiles.image (projectPeriodicTile n a b) := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, rfl⟩
    obtain ⟨e, he, hp⟩ := Finset.mem_image.mp h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact ⟨j, Finset.mem_range.mp hj, hp.symm⟩
  obtain ⟨i, hi, h0⟩ := hm 0 (by omega)
  obtain ⟨j, hj, h1⟩ := hm 1 (by omega)
  have ho : K.orientation = L.orientation := by
    have h := congrArg Prod.snd h0
    simpa only [projectPeriodicTile, (K.tile_adj 0).2, (L.tile_adj i).2] using h
  have hperiod (m k : ℕ) (h : projectPeriodicTile n a b (K.tile m) =
      projectPeriodicTile n a b (L.tile k)) :
      (K.start + m • rowStep K.orientation K.direction) -
        (L.start + k • rowStep L.orientation L.direction) ∈ diagonalLattice n a b := by
    have h' := congrArg Prod.fst h
    have hq : quotientHex (diagonalLattice n a b) (K.tile m).1 =
        quotientHex (diagonalLattice n a b) (L.tile k).1 := by
      simpa [projectPeriodicTile, StraightRow.tile, blackVertex] using h'
    exact ((quotientHex_eq_iff _ _ _).mp hq).1
  have hsub := (diagonalLattice n a b).sub_mem (hperiod 1 j h1) (hperiod 0 i h0)
  change _ ∈ (diagonalPeriods n a b).range at hsub
  obtain ⟨p, hp⟩ := hsub
  have hp0 : p = 0 := by
    apply diagonalPeriods_small n a b ((L.length : ℤ) + 1) hs p
    all_goals rw [hp]
    all_goals rcases K with ⟨x, q, d, l⟩
    all_goals rcases L with ⟨y, r, e, m⟩
    all_goals change i < m at hi
    all_goals change j < m at hj
    all_goals dsimp at ho ⊢
    all_goals subst r
    all_goals fin_cases q <;> fin_cases d <;> fin_cases e <;>
      simp [rowStep, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, abs_le] <;> omega
  have hz : (K.start + 1 • rowStep K.orientation K.direction -
      (L.start + j • rowStep L.orientation L.direction)) -
      (K.start + 0 • rowStep K.orientation K.direction -
      (L.start + i • rowStep L.orientation L.direction)) = 0 := by
    rw [← hp, hp0, map_zero]
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  rcases K with ⟨x, q, d, l⟩
  rcases L with ⟨y, r, e, m⟩
  dsimp at ho
  subst r
  fin_cases q <;> fin_cases d <;> fin_cases e <;>
    simp [rowStep, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx hy ⊢ <;> omega

/-- A row confined to a flat ball has length at most three times its radius plus one. -/
theorem straightRow_length_le_of_centers (K : StraightRow) (center : DiagonalPoint) (r : ℝ)
    (hr : 0 ≤ r) (hb : ∀ e ∈ K.tiles, periodDistance true (triangleCenter e.1) center ≤ r) :
    (K.length : ℝ) ≤ 3 * r + 1 := by
  have bound (p : DiagonalPoint) (hp : periodDistance true p center ≤ r) :
      -3 * r ≤ 2 * (p.1 - center.1) ∧ 2 * (p.1 - center.1) ≤ 3 * r ∧
      -3 * r ≤ 2 * (p.2 - center.2) ∧ 2 * (p.2 - center.2) ≤ 3 * r := by
    have hnon : 0 ≤ triangularDistanceSq p center := by
      simp only [triangularDistanceSq]
      nlinarith [sq_nonneg ((p.1 - center.1) - (p.2 - center.2)),
        sq_nonneg (p.1 - center.1), sq_nonneg (p.2 - center.2)]
    have hs := Real.sq_sqrt hnon
    have hd : 0 ≤ periodDistance true p center := by simp [periodDistance, Real.sqrt_nonneg]
    have hsq : (periodDistance true p center)^2 = triangularDistanceSq p center := by
      simpa [periodDistance] using hs
    have hx : 4 * (p.1 - center.1)^2 ≤ 9 * r^2 := by
      simp only [triangularDistanceSq] at hsq
      nlinarith [sq_nonneg ((p.1 - center.1) - 2 * (p.2 - center.2)),
        sq_nonneg (r - periodDistance true p center)]
    have hy : 4 * (p.2 - center.2)^2 ≤ 9 * r^2 := by
      simp only [triangularDistanceSq] at hsq
      nlinarith [sq_nonneg ((p.2 - center.2) - 2 * (p.1 - center.1)),
        sq_nonneg (r - periodDistance true p center)]
    constructor
    · nlinarith [sq_nonneg (2 * (p.1 - center.1) - 3 * r)]
    constructor
    · nlinarith [sq_nonneg (2 * (p.1 - center.1) + 3 * r)]
    constructor
    · nlinarith [sq_nonneg (2 * (p.2 - center.2) - 3 * r)]
    · nlinarith [sq_nonneg (2 * (p.2 - center.2) + 3 * r)]
  by_cases hk : K.length = 0
  · simp only [hk, Nat.cast_zero]; linarith
  · let m := K.length - 1
    have hm : m < K.length := by dsimp [m]; omega
    have hzero : 0 < K.length := Nat.pos_of_ne_zero hk
    have h0 := bound _ (hb (K.tile 0) (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hzero, rfl⟩))
    have h1 := bound _ (hb (K.tile m) (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
    rcases h0 with ⟨hx0, _, hy0, _⟩
    rcases h1 with ⟨_, hx1, _, hy1⟩
    have hlen : (m : ℝ) + 1 = K.length := by dsimp [m]; exact_mod_cast Nat.sub_add_cancel hzero
    rcases K with ⟨p, a, d, l⟩
    fin_cases a <;> fin_cases d <;>
      simp [StraightRow.tile, rowStep, triangleCenter, latticePoint, blackVertex,
        Prod.fst_add, Prod.snd_add] at * <;> linarith

variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' S,
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))
    (h : SosLocalPlanarHistory φ S)
    (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (G₁ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (hfaces : ∀ g, ∀ q ∈ h.innerFootprint g,
      q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)

    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)

/-- A short nonsingleton chart incidence has the same selected and planar row class. -/
theorem planarHistory_copyHistory_piece_class_of_short_row
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ K.length) (hs : 2 * ((K.length : ℤ) + 1) < (n : ℕ)) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  have hkInj : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (K.tiles : Set _) := by
    rw [hK]
    exact (planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C).mono
      (planarHistory_componentSliceTiles_subset h hS p)
  have hc' : 2 ≤ (planarHistory_componentSliceTiles h hS p).card := by
    rw [← hK, K.card_tiles]
    exact hc
  apply planarHistory_copyHistory_piece_exists_class_of_no_zero_alternative φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hc'
  intro hd ⟨L, hL, hLa, hLd⟩
  have hp : K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) =
      L.tiles.image (projectPeriodicTile n Θ₁ Θ₂) := by
    simpa only [hK, projectedPieceTiles] using hL
  have hlen : L.length = K.length := by
    have hh := congrArg Finset.card hp
    rw [Finset.card_image_iff.mpr hkInj, Finset.card_image_iff.mpr hLa.2,
      K.card_tiles, L.card_tiles] at hh
    exact hh.symm
  have he := shortProjectedRows_direction_eq K L hc (by simpa only [hlen] using hs) hp
  rw [hd, hLd] at he
  contradiction

/-- A nonsingleton incidence confined to a small flat ball keeps its row class. -/
theorem planarHistory_copyHistory_piece_class_of_ball
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ K.length) (center : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ e ∈ planarHistory_componentSliceTiles h hS p,
      periodDistance true (triangleCenter e.1) center ≤ r)
    (hn : 6 * r + 4 < (n : ℝ)) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  apply planarHistory_copyHistory_piece_class_of_short_row φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hc
  have hl := straightRow_length_le_of_centers K center r hr (by simpa only [hK] using hb)
  have hs : 2 * ((K.length : ℝ) + 1) < (n : ℝ) := by linarith
  exact_mod_cast hs

/-- The selected-union small-chart hypotheses supply the row-class comparison. -/
theorem planarHistory_copyHistory_piece_class_of_small_chart
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ K.length) (Q : Finset (HexVertex × HexVertex))
    (hQ : h.componentTiles hS C ⊆ Q) (center : DiagonalPoint) (r R : ℝ)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hb : ∀ e ∈ Q, periodDistance true (triangleCenter e.1) center ≤ r)
    (hn : 6 * (r + R + 10) < (n : ℝ)) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  apply planarHistory_copyHistory_piece_class_of_ball φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hc center r hr
  · intro e he
    exact hb e (hQ (planarHistory_componentSliceTiles_subset h hS p he))
  · linarith

end
end TiltedIsing.Impl.Transfer
