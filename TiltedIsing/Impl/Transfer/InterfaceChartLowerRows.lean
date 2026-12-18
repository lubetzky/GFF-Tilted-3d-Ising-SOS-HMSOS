-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartActualSliceClasses
public import TiltedIsing.Impl.Interface.InterfaceLowerCover
import TiltedIsing.Impl.Transfer.InterfaceChartSingletonExact

/-! # Planar representatives for every actual lower-cover row -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance chartLowerRowsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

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

/-- Each row of the actual lower cover has an unquotiented slice representative
with the same tile projection, row class and length. -/
theorem planarHistory_copyHistory_lowerRow_of_ball
    (C : h.overlapGraph.ConnectedComponent)
    (center : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ e ∈ h.componentTiles hS C, periodDistance true (triangleCenter e.1) center ≤ r)
    (hn : 6 * r + 4 < (n : ℝ)) (J : StraightRow)
    (hJ : Sum.inr J ∈ lowerPieces
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)) :
    ∃ p : SosPlanarComponentSlice h C, ∃ K : StraightRow,
      K.tiles = planarHistory_componentSliceTiles h hS p ∧ 2 ≤ K.length ∧
      J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) ∧
      J.length = K.length ∧ rowClass J = rowClass K := by
  let e := planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hJ
  let p := e.symm i
  have hei : e p = i := e.apply_symm_apply i
  have hsel : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (e p) = .inr J := by
    rw [hei]
    exact hi
  have hc := (planarHistory_copyHistory_piece_row_iff
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p).mp ⟨J, hsel⟩
  obtain ⟨K, J', ht, hJ', hclass⟩ := planarHistory_copyHistory_actual_piece_class_of_ball
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p hc center r hr
    (fun t ht => hb t (planarHistory_componentSliceTiles_subset h hS p ht)) hn
  have hJ'e : J' = J := Sum.inr.inj (hJ'.symm.trans hsel)
  subst J'
  have hp := planarHistory_copyHistory_pieceEquiv_tiles
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow _ _ (e p)) =
    (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) at hp
  rw [hsel, ← ht] at hp
  have hlen : J.length = K.length := by
    have hjInj := (sosStackCover _ _).rowsProjectInjectively (e p) J hsel
    have hkInj : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (K.tiles : Set _) := by
      rw [ht]
      exact (planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C).mono
        (planarHistory_componentSliceTiles_subset h hS p)
    have hcard := congrArg Finset.card hp
    change (J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)).card =
      (K.tiles.image (projectPeriodicTile n Θ₁ Θ₂)).card at hcard
    rwa [Finset.card_image_iff.mpr hjInj, Finset.card_image_iff.mpr hkInj,
      J.card_tiles, K.card_tiles] at hcard
  exact ⟨p, K, ht, by simpa only [← ht, K.card_tiles] using hc, hp, hlen, hclass⟩

/-- Each nonsingleton planar slice contributes an actual lower row of the
same class and length in the copied chart. -/
theorem planarHistory_copyHistory_lowerRow_for_slice_of_ball
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ K.length) (center : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ e ∈ h.componentTiles hS C, periodDistance true (triangleCenter e.1) center ≤ r)
    (hn : 6 * r + 4 < (n : ℝ)) :
    ∃ J, Sum.inr J ∈ lowerPieces
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) ∧
      J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) ∧
      J.length = K.length ∧ rowClass J = rowClass K := by
  let e := planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C
  obtain ⟨J, hJ, hclass⟩ := planarHistory_copyHistory_piece_class_of_ball
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hc center r hr
    (fun t ht => hb t (planarHistory_componentSliceTiles_subset h hS p ht)) hn
  have hp := planarHistory_copyHistory_pieceEquiv_tiles
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow _ _ (e p)) = _ at hp
  change sosStackCoverActualPieceRow _ _ (e p) = .inr J at hJ
  rw [hJ, ← hK] at hp
  have hjInj := (sosStackCover _ _).rowsProjectInjectively (e p) J hJ
  have hpc := planarHistory_copyHistory_pieceEquiv_card
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  change (projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow _ _ (e p))).card = _ at hpc
  rw [hJ, ← hK, K.card_tiles] at hpc
  change (J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)).card = K.length at hpc
  rw [Finset.card_image_iff.mpr hjInj, J.card_tiles] at hpc
  exact ⟨J, Finset.mem_image.mpr ⟨e p, Finset.mem_univ _, hJ⟩, hp, hpc, hclass⟩

end
end TiltedIsing.Impl.Transfer
