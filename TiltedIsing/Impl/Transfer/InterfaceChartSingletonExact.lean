-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartSingleton
public import TiltedIsing.Impl.Transfer.InterfaceChartSliceNonempty

/-! # Exact singleton test for an embedded history chart -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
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

/-- The actual selector chooses a dot exactly for a one-tile planar incidence. -/
theorem planarHistory_copyHistory_piece_singleton_iff
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C) :
    (∃ e, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inl e) ↔
    (planarHistory_componentSliceTiles h hS p).card = 1 := by
  constructor
  · rintro ⟨e, he⟩
    have hc := planarHistory_copyHistory_pieceEquiv_card φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
    change (projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow _ _ _)).card = _ at hc
    rw [he] at hc
    simpa [projectedPieceTiles] using hc.symm
  · exact planarHistory_copyHistory_piece_singleton φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p

/-- The selector chooses a row exactly when the planar incidence has at least two tiles. -/
theorem planarHistory_copyHistory_piece_row_iff
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C) :
    (∃ J, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J) ↔
    2 ≤ (planarHistory_componentSliceTiles h hS p).card := by
  have hpos := Finset.card_pos.mpr (planarHistory_componentSliceTiles_nonempty h hS p)
  have hs := planarHistory_copyHistory_piece_singleton_iff φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  constructor
  · rintro ⟨J, hJ⟩
    have hne : (planarHistory_componentSliceTiles h hS p).card ≠ 1 := by
      intro hc
      obtain ⟨e, he⟩ := hs.mpr hc
      rw [hJ] at he
      cases he
    omega
  · intro hc
    cases he : sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) with
    | inl e =>
      have hcard := hs.mp ⟨e, he⟩
      omega
    | inr J => exact ⟨J, rfl⟩

end
end TiltedIsing.Impl.Transfer
