-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartPlanarSliceRows
public import TiltedIsing.Impl.Transfer.InterfaceChartRowSmallDirection

/-! # Actual slice classes in an embedded ball -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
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

/-- A nonsingleton actual planar slice and its copied selected row have the
same class in an embedded small ball. The planar row is obtained from the
literal slice, with no row-representation premise. -/
theorem planarHistory_copyHistory_actual_piece_class_of_ball
    (C : h.overlapGraph.ConnectedComponent) (p : SosPlanarComponentSlice h C)
    (hc : 2 ≤ (planarHistory_componentSliceTiles h hS p).card)
    (center : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ e ∈ planarHistory_componentSliceTiles h hS p,
      periodDistance true (triangleCenter e.1) center ≤ r)
    (hn : 6 * r + 4 < (n : ℝ)) :
    ∃ K J : StraightRow, K.tiles = planarHistory_componentSliceTiles h hS p ∧
      sosStackCoverActualPieceRow
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
        (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = .inr J ∧
      rowClass J = rowClass K := by
  obtain ⟨K, hK⟩ := planarHistory_componentSliceTiles_eq_straightRow hφ h hS p
  have hlen : 2 ≤ K.length := by simpa only [← hK, K.card_tiles] using hc
  obtain ⟨J, hJ, hclass⟩ := planarHistory_copyHistory_piece_class_of_ball
    φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p K hK hlen center r hr hb hn
  exact ⟨K, J, hK, hJ, hclass⟩

end
end TiltedIsing.Impl.Transfer
