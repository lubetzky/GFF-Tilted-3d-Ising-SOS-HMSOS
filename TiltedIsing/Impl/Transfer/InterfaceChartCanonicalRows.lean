-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartCanonicalSelector
public import TiltedIsing.Impl.Transfer.InterfaceChartSingleton
public import TiltedIsing.Impl.Transfer.InterfaceChartCanonicalSelector
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes

/-! # Canonical rows of copied planar incidences -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance chartRowsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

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

/-- A copied planar slice with at least two tiles is selected as a row. -/
theorem planarHistory_copyHistory_piece_row_of_card_ge_two
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let i := planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  have hcard : 2 ≤ (projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow k D i)).card := by
    have he := planarHistory_copyHistory_pieceEquiv_card φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
    simp only [sosStackCoverComponentPeriodicPieces] at he
    change (projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow k D i)).card = _ at he
    omega
  cases he : sosStackCoverActualPieceRow k D i with
  | inl e =>
    rw [he] at hcard
    simp [projectedPieceTiles] at hcard
  | inr J => exact ⟨J, rfl⟩

/-- The direction-zero test for a copied nonsingleton incidence is expressed by
admissible row representatives of the projected planar slice. -/
theorem planarHistory_copyHistory_piece_direction_zero_iff_of_card_ge_two
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      (J.direction = 0 ↔ ∃ K : StraightRow,
        (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) =
          projectedPieceTiles n Θ₁ Θ₂ (.inr K) ∧
        ((K.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (K.tiles : Set _)) ∧ K.direction = 0) := by
  obtain ⟨J, hJ⟩ := planarHistory_copyHistory_piece_row_of_card_ge_two φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p hc
  refine ⟨J, hJ, ?_⟩
  have hs := sosStackCoverActualPieceRow_direction_zero_iff _ _ _ J hJ
  rw [sosStackCoverActualPieceRow_occurrence_eq] at hs
  have he := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  simp only [sosStackCoverComponentPeriodicPieces] at he
  rw [he] at hs
  exact hs

/-- A selected row has exactly the length of its planar incidence slice. -/
theorem planarHistory_copyHistory_piece_length_of_selected_row
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (J : StraightRow)
    (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J) :
    J.length = (planarHistory_componentSliceTiles h hS p).card := by
  have hc := planarHistory_copyHistory_pieceEquiv_card φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  simp only [sosStackCoverComponentPeriodicPieces] at hc
  change (projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow
    (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
    (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))).card = _ at hc
  rw [hJ] at hc
  change (J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)).card = _ at hc
  rw [Finset.card_image_iff.mpr (sosStackCoverActualPieceRow_injective _ _ _ J hJ), J.card_tiles] at hc
  exact hc

/-- A nonsingleton planar slice selects a row of the same cardinality. -/
theorem planarHistory_copyHistory_piece_row_length_of_card_ge_two
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      J.length = (planarHistory_componentSliceTiles h hS p).card := by
  obtain ⟨J, hJ⟩ := planarHistory_copyHistory_piece_row_of_card_ge_two φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p hc
  exact ⟨J, hJ, planarHistory_copyHistory_piece_length_of_selected_row φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p J hJ⟩

/-- Every planar tile in a copied incidence has the orientation of its selected row. -/
theorem planarHistory_copyHistory_piece_orientation_of_selected_row
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (J : StraightRow)
    (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J)
    (e : HexVertex × HexVertex) (he : e ∈ planarHistory_componentSliceTiles h hS p) :
    edgeOrientation e.1 e.2 = J.orientation := by
  have ht := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  simp only [sosStackCoverComponentPeriodicPieces] at ht
  change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow
    (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
    (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p)) = _ at ht
  rw [hJ] at ht
  change J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = _ at ht
  have hm : projectPeriodicTile n Θ₁ Θ₂ e ∈ J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) := by
    rw [ht]
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hm
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  have ho := congrArg Prod.snd hxq
  change edgeOrientation (J.tile k).1 (J.tile k).2 = edgeOrientation e.1 e.2 at ho
  exact ho.symm.trans (J.tile_adj k).2

/-- A direction-zero planar row representing the incidence forces the actual
copied selector to use direction zero. Its admissibility follows from the
component footprint and the chart's injectivity. -/
theorem planarHistory_copyHistory_piece_direction_zero_of_planar_row
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hd : K.direction = 0) (J : StraightRow)
    (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J) :
    J.direction = 0 := by
  apply (sosStackCoverActualPieceRow_direction_zero_iff _ _ _ J hJ).mpr
  refine ⟨K, ?_, ?_, hd⟩
  · rw [sosStackCoverActualPieceRow_occurrence_eq, hJ]
    have ht := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
    simp only [sosStackCoverComponentPeriodicPieces, hJ] at ht
    apply ht.trans
    change _ = K.tiles.image (projectPeriodicTile n Θ₁ Θ₂)
    rw [hK]
  · constructor
    · rw [hK]
      exact planarHistory_componentSliceTiles_subset_tiling φ hφ S hS h p
    · rw [hK]
      exact (planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C).mono
        (planarHistory_componentSliceTiles_subset h hS p)

/-- Each tile of the planar slice has a unique corresponding tile in the
selected periodic row. This is the pointwise form of the incidence-image equality. -/
theorem planarHistory_copyHistory_piece_unique_row_tile
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (J : StraightRow)
    (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J)
    (e : HexVertex × HexVertex) (he : e ∈ planarHistory_componentSliceTiles h hS p) :
    ∃! x, x ∈ J.tiles ∧ projectPeriodicTile n Θ₁ Θ₂ x = projectPeriodicTile n Θ₁ Θ₂ e := by
  have ht := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  simp only [sosStackCoverComponentPeriodicPieces, hJ] at ht
  change J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = _ at ht
  have hm : projectPeriodicTile n Θ₁ Θ₂ e ∈ J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) := by
    rw [ht]
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
  refine ⟨x, ⟨hx, hxe⟩, ?_⟩
  intro y hy
  exact sosStackCoverActualPieceRow_injective _ _ _ J hJ hy.1 hx (hy.2.trans hxe.symm)

/-- The incidence-image equality gives a unique tile correspondence in both
 directions between a planar slice and its selected row. -/
theorem planarHistory_copyHistory_piece_tile_correspondence
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (J : StraightRow)
    (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J) :
    (∀ e ∈ planarHistory_componentSliceTiles h hS p,
      ∃! x, x ∈ J.tiles ∧ projectPeriodicTile n Θ₁ Θ₂ x = projectPeriodicTile n Θ₁ Θ₂ e) ∧
    (∀ x ∈ J.tiles,
      ∃! e, e ∈ planarHistory_componentSliceTiles h hS p ∧
        projectPeriodicTile n Θ₁ Θ₂ e = projectPeriodicTile n Θ₁ Θ₂ x) := by
  refine ⟨fun e he => planarHistory_copyHistory_piece_unique_row_tile φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p J hJ e he, ?_⟩
  intro x hx
  have ht := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  simp only [sosStackCoverComponentPeriodicPieces, hJ] at ht
  change J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = _ at ht
  have hm : projectPeriodicTile n Θ₁ Θ₂ x ∈ (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) := by
    rw [← ht]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨e, he, hex⟩ := Finset.mem_image.mp hm
  refine ⟨e, ⟨he, hex⟩, ?_⟩
  intro y hy
  exact ((planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C).mono
    (planarHistory_componentSliceTiles_subset h hS p)) hy.1 he (hy.2.trans hex.symm)

/-- A nonempty direction-zero planar representative and the selected copied
row have the same row class. -/
theorem planarHistory_copyHistory_piece_class_of_direction_zero
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K J : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hk : 0 < K.length) (hd : K.direction = 0)
    (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J) :
    rowClass J = rowClass K := by
  have hjd := planarHistory_copyHistory_piece_direction_zero_of_planar_row φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hd J hJ
  have he : K.tile 0 ∈ planarHistory_componentSliceTiles h hS p := by
    rw [← hK]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩
  have ho := planarHistory_copyHistory_piece_orientation_of_selected_row φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p J hJ (K.tile 0) he
  have ho' : K.orientation = J.orientation := (K.tile_adj 0).2.symm.trans ho
  simp only [rowClass, ho', hjd, hd]

/-- A copied nonsingleton incidence with a direction-zero planar row is
selected in the planar row's class. -/
theorem planarHistory_copyHistory_piece_exists_class_of_direction_zero
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card) (hd : K.direction = 0) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  obtain ⟨J, hJ⟩ := planarHistory_copyHistory_piece_row_of_card_ge_two φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p hc
  have hk : 0 < K.length := by
    have he : K.length = (planarHistory_componentSliceTiles h hS p).card := by
      simpa only [K.card_tiles] using congrArg Finset.card hK
    omega
  exact ⟨J, hJ, planarHistory_copyHistory_piece_class_of_direction_zero φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K J hK hk hd hJ⟩

end
end TiltedIsing.Impl.Transfer
