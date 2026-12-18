-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicRetainedTests
public import TiltedIsing.Impl.Transfer.InterfaceTranslateCanonicalIncidence

/-! # Canonical singleton pieces in an embedded history chart -/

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

/-- A one-tile planar incidence is selected as a singleton in the actual copied history. -/
theorem planarHistory_copyHistory_piece_singleton (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarComponentSlice h C) (hc : (planarHistory_componentSliceTiles h hS p).card = 1) :
    ∃ e, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inl e := by
  apply sosStackCoverActualPieceRow_card_one
  rw [sosStackCoverActualPieceRow_occurrence_eq]
  exact (planarHistory_copyHistory_pieceEquiv_card φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p).trans hc

/-- A singleton incidence selects a lift of its actual planar tile. -/
theorem planarHistory_copyHistory_piece_singleton_project (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarComponentSlice h C) (t : HexVertex × HexVertex)
    (ht : planarHistory_componentSliceTiles h hS p = {t}) :
    ∃ e, sosStackCoverActualPieceRow
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inl e ∧
      projectPeriodicTile n Θ₁ Θ₂ e = projectPeriodicTile n Θ₁ Θ₂ t := by
  obtain ⟨e, he⟩ := planarHistory_copyHistory_piece_singleton φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p (by rw [ht]; simp)
  refine ⟨e, he, ?_⟩
  have hp := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  change projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow _ _ _) = _ at hp
  rw [he, ht] at hp
  simpa [projectedPieceTiles] using hp

end
end TiltedIsing.Impl.Transfer
