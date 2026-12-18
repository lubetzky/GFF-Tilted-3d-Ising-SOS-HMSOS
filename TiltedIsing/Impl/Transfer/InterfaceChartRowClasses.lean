-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartPlanarRowDirection

/-! # Row classes for embedded chart incidences -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance chartRowClassesTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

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

/-- A planar row and the actual selected row have the same class if a
    direction-one planar row has no admissible direction-zero periodic representative. -/
theorem planarHistory_copyHistory_piece_exists_class_of_no_zero_alternative
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card)
    (hno : K.direction = 1 → ¬ ∃ L : StraightRow,
        (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) =
          projectedPieceTiles n Θ₁ Θ₂ (.inr L) ∧
        ((L.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (L.tiles : Set _)) ∧ L.direction = 0) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  obtain ⟨J, hJ, hzero⟩ := planarHistory_copyHistory_piece_direction_zero_iff_of_card_ge_two φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p hc
  have hk : 0 < K.length := by
    have he : K.length = (planarHistory_componentSliceTiles h hS p).card := by
      simpa only [K.card_tiles] using congrArg Finset.card hK
    omega
  have he : K.tile 0 ∈ planarHistory_componentSliceTiles h hS p := by
    rw [← hK]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩
  have ho := planarHistory_copyHistory_piece_orientation_of_selected_row φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p J hJ (K.tile 0) he
  have ho' : K.orientation = J.orientation := (K.tile_adj 0).2.symm.trans ho
  have hd : J.direction = K.direction := by
    by_cases hkd : K.direction = 0
    · exact (planarHistory_copyHistory_piece_direction_zero_of_planar_row φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hkd J hJ).trans hkd.symm
    · have hk1 : K.direction = 1 := by omega
      have hj0 : J.direction ≠ 0 := fun hz => hno hk1 (hzero.mp hz)
      have hj1 : J.direction = 1 := by omega
      exact hj1.trans hk1.symm
  exact ⟨J, hJ, by simp only [rowClass, ho', hd]⟩

/-- A consistent planar lift of each admissible periodic row supplies the
    direction condition needed for class preservation. -/
theorem planarHistory_copyHistory_piece_exists_class_of_row_lifts
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card)
    (hlift : ∀ L : StraightRow,
        (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) =
          projectedPieceTiles n Θ₁ Θ₂ (.inr L) →
        ((L.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (L.tiles : Set _)) →
        ∃ R : StraightRow, R.tiles = planarHistory_componentSliceTiles h hS p ∧
          R.direction = L.direction) :
    ∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  apply planarHistory_copyHistory_piece_exists_class_of_no_zero_alternative φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hc
  intro hk ⟨L, hL, ha, hd⟩
  obtain ⟨R, hR, hr⟩ := hlift L hL ha
  have he := planarHistory_componentSlice_row_direction_unique h hS p K R hK hR hc
  rw [hk, hr, hd] at he
  contradiction

/-- The actual selected row has the planar class under consistent row lifts. -/
theorem planarHistory_copyHistory_piece_class_of_row_lifts
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (K : StraightRow) (hK : K.tiles = planarHistory_componentSliceTiles h hS p)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card)
    (hlift : ∀ L : StraightRow,
        (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) =
          projectedPieceTiles n Θ₁ Θ₂ (.inr L) →
        ((L.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (L.tiles : Set _)) →
        ∃ R : StraightRow, R.tiles = planarHistory_componentSliceTiles h hS p ∧
          R.direction = L.direction)
    (J : StraightRow) (hJ : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J) :
    rowClass J = rowClass K := by
  obtain ⟨J', hJ', hclass⟩ := planarHistory_copyHistory_piece_exists_class_of_row_lifts φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hc hlift
  rw [hJ] at hJ'
  cases hJ'
  exact hclass

end
end TiltedIsing.Impl.Transfer
