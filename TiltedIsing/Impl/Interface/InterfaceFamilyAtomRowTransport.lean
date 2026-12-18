-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyVerticalRowTransport
import TiltedIsing.Impl.Transfer.InterfaceChartLowerRebaseRows

/-! # Row transport from the actual lower and third-stage family pieces -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- An atom copied in the two embedded charts contributes corresponding rows
to both family covers. The correspondence preserves each row's class and cutoff
length, with the same planar tile set projecting to its actual quotient tiles. -/
theorem familyPieces_swap_atom_rows_of_ball_of_buffer
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (hlow' : (interfacePlanarSwap_history H P hP hψP hD).lower.modificationWindow ⊆ ch'.W)
    (hvert' : ∀ d ∈ (interfacePlanarSwap_history H P hP hψP hD).vertical,
      ∀ c, c ∉ ch'.W → d.1.1 c = (interfacePlanarSwap_history H P hP hψP hD).lower.finalState.1 c)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (hz : z ∈ B)
    (z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ) (hz' : z' ∈ B')
    (hH : z.history = interfaceCopyHistory ch H hlow hvert)
    (hH' : z'.history = interfaceCopyHistory ch' (interfacePlanarSwap_history H P hP hψP hD)
      hlow' hvert')
    (buffer : ∀ e : ↥H.vertical, ∀ x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1),
      ∀ y, sqStarDist x y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2) :
    let h := planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩
    let h' := planarHistory_localize ψ ch'.W hψ
      ⟨(interfacePlanarSwap_history H P hP hψP hD).lower, hlow'⟩
    ∀ (_G₀ : PlanarHistoryFootprintEmbedding n a b 0 (ch.W : Set Cube) h.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 φ.1))
    (_G₁ : PlanarHistoryFootprintEmbedding n a b 1 (ch.W : Set Cube) h.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h.intermediate.1))
    (_G₀' : PlanarHistoryFootprintEmbedding n' a' b' 0 (ch'.W : Set Cube) h'.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 ψ.1))
    (_G₁' : PlanarHistoryFootprintEmbedding n' a' b' 1 (ch'.W : Set Cube) h'.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h'.intermediate.1))
    (_hfaces : ∀ d, ∀ q ∈ h.innerFootprint d,
      q.1.1 ∈ ch.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch.T)
    (_hfaces' : ∀ d, ∀ q ∈ h'.innerFootprint d,
      q.1.1 ∈ ch'.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch'.T)
    (_hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) h.footprint)
    (_hinj' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) h'.footprint)
    (o : DiagonalPoint) (r : ℝ) (_hr : 0 ≤ r)
    (_hb : ∀ C, ∀ t ∈ h.componentTiles ch.W.finite_toSet C,
      periodDistance true (triangleCenter t.1) o ≤ r)
    (_hb' : ∀ C, ∀ t ∈ h'.componentTiles ch'.W.finite_toSet C,
      periodDistance true (triangleCenter t.1) o ≤ r)
    (_hn : 6 * r + 4 < (n : ℝ)) (_hn' : 6 * r + 4 < (n' : ℝ)),
    let matched := fun J J' : StraightRow => ∃ K : StraightRow,
      projectedPieceTiles n a b (.inr J) = K.tiles.image (projectPeriodicTile n a b) ∧
      projectedPieceTiles n' a' b' (.inr J') = K.tiles.image (projectPeriodicTile n' a' b') ∧
      J.length = J'.length ∧ rowClass J = rowClass J' ∧
      (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 ∧
      (K.tiles : Set _) ⊆ SosLocalPlanarHistory.faceTile '' P
    (∀ J, Sum.inr J ∈ atomPieces z → ∃ J', Sum.inr J' ∈ familyPieces B' ∧ matched J J') ∧
    (∀ J', Sum.inr J' ∈ atomPieces z' → ∃ J, Sum.inr J ∈ familyPieces B ∧ matched J J') := by
  dsimp only
  intro G₀ G₁ G₀' G₁' hfaces hfaces' hinj hinj' o r hr hb hb' hn hn'
  obtain ⟨e, he⟩ := interfaceCopyLower_rebase_rows_of_ball φ hφ ψ hψ ch ch'
    ⟨H.lower, hlow⟩ P hP hψP hlow' G₀ G₁ G₀' G₁' hfaces hfaces' hinj hinj'
    o r hr hb hb' hn hn'
  obtain ⟨hv, hv'⟩ := familyPieces_swap_vertical_rows_of_buffer
    (referenceGraph φ hφ) (referenceGraph ψ hψ) ch ch' H P hP hψP hD hlow hvert hlow' hvert' B B' z hz z' hz' hH hH' buffer
  constructor
  · intro J hJ
    rcases (mem_atomPieces_iff z _).mp hJ with ⟨C, hC⟩ | ⟨d, hd, hj⟩
    · have hc : ∃ C, Sum.inr J ∈ lowerPieces (interfaceCopyLower ch H hlow).1 C := by
        have h : ∃ C, Sum.inr J ∈ lowerPieces z.history.lower C := ⟨C, hC⟩
        rwa [hH] at h
      obtain ⟨C, hC⟩ := hc
      obtain ⟨J', hJ', K, hK, hK', hl, hclass, hKφ, hKψ, hKP⟩ := (he C).1 J hC
      refine ⟨J', (familyPieces_row_mem_iff B' J').mpr ⟨z', hz', ?_⟩, K, ?_, ?_, hl, hclass, hKφ, hKψ, hKP⟩
      · apply (mem_atomPieces_iff z' _).mpr
        left
        rw [hH']
        exact ⟨e C, hJ'⟩
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => t ∈ F) hK)
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n' a' b') => t ∈ F) hK')
    · have h : ∃ d ∈ z.history.verticalDefects, Sum.inr J ∈
          thirdStagePieces φ.1 (axisDefectStackCoverSlots d) := ⟨d, hd, hj⟩
      rw [hH] at h
      obtain ⟨d, hd, hj⟩ := h
      obtain ⟨i, hi, hj⟩ := (mem_thirdStagePieces_iff _ _ _).mp hj
      have hk : i.2 ≠ 0 := by
        intro hz
        simp [thirdPieceOf, hz] at hj
      have hJ : verticalWallRow φ.1 (slotRep i.1) (kindWall i.2) = J := by
        simpa [thirdPieceOf, hk] using hj
      rw [← hJ]
      exact hv ⟨d, hd⟩ i hk hi
  · intro J' hJ'
    rcases (mem_atomPieces_iff z' _).mp hJ' with ⟨C', hC'⟩ | ⟨d', hd', hj⟩
    · have hc : ∃ C', Sum.inr J' ∈ lowerPieces
          (interfaceCopyLower ch' (interfacePlanarSwap_history H P hP hψP hD) hlow').1 C' := by
        have h : ∃ C', Sum.inr J' ∈ lowerPieces z'.history.lower C' := ⟨C', hC'⟩
        rwa [hH'] at h
      obtain ⟨C', hC'⟩ := hc
      obtain ⟨C, rfl⟩ := e.surjective C'
      obtain ⟨J, hJ, K, hK, hK', hl, hclass, hKφ, hKψ, hKP⟩ := (he C).2 J' hC'
      refine ⟨J, (familyPieces_row_mem_iff B J).mpr ⟨z, hz, ?_⟩, K, ?_, ?_, hl, hclass, hKφ, hKψ, hKP⟩
      · apply (mem_atomPieces_iff z _).mpr
        left
        rw [hH]
        exact ⟨C, hJ⟩
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => t ∈ F) hK)
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n' a' b') => t ∈ F) hK')
    · have h : ∃ d' ∈ z'.history.verticalDefects, Sum.inr J' ∈
          thirdStagePieces ψ.1 (axisDefectStackCoverSlots d') := ⟨d', hd', hj⟩
      rw [hH'] at h
      obtain ⟨d', hd', hj⟩ := h
      obtain ⟨i', hi, hj⟩ := (mem_thirdStagePieces_iff _ _ _).mp hj
      have hk : i'.2 ≠ 0 := by
        intro hz
        simp [thirdPieceOf, hz] at hj
      have hJ' : verticalWallRow ψ.1 (slotRep i'.1) (kindWall i'.2) = J' := by
        simpa [thirdPieceOf, hk] using hj
      rw [← hJ']
      exact hv' ⟨d', hd'⟩ i' hk hi

end
end TiltedIsing.Impl.Interface
