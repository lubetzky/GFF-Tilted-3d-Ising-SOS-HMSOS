-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyVerticalSlotLift

/-! # Matching all actual third-stage rows across embedded charts -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem familyPieces_swap_vertical_of_planar_slot
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (hG : IsGraphConfiguration φ.1) (hG' : IsGraphConfiguration ψ.1)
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
    (e : ↥H.vertical) (x : Square) (k : Fin 3) (hk : k ≠ 0)
    (hx : x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1))
    (hnext : verticalNeighbor x (kindWall k) ∈
      nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1))
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2) :
    let J := verticalWallRow φ.1 (slotRep (QuotientAddGroup.mk x : VSlot n a b)) (kindWall k)
    let J' := verticalWallRow ψ.1 (slotRep (QuotientAddGroup.mk x : VSlot n' a' b')) (kindWall k)
    Sum.inr J ∈ familyPieces B ∧ Sum.inr J' ∈ familyPieces B' ∧
    ∃ K : StraightRow, projectedPieceTiles n a b (.inr J) =
        K.tiles.image (projectPeriodicTile n a b) ∧
      projectedPieceTiles n' a' b' (.inr J') = K.tiles.image (projectPeriodicTile n' a' b') ∧
      J.length = J'.length ∧ rowClass J = rowClass J' ∧
      (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 ∧
      (K.tiles : Set _) ⊆ SosLocalPlanarHistory.faceTile '' P := by
  let e' := interfacePlanarSwap_defect_of_commonFootprints H P hP hψP e (hD e)
  have he' : e' ∈ (interfacePlanarSwap_history H P hP hψP hD).vertical := by
    change e' ∈ interfacePlanarSwap_family H P hP hψP hD
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  have hsupport : axisDefectSupport 2 e'.1.1 (H.lower.rebaseFinal _) =
      axisDefectSupport 2 e.1.1.1 H.lower.finalState.1 :=
    interfacePlanarSwap_defect_support H P hP hψP e (hD e)
  obtain ⟨d, hd, hw⟩ := interfaceCopyHistory_vertical_wall ch H hlow hvert e.1 e.2 x k
    (fun z hz y hy => (hv z hz y hy).1)
  obtain ⟨d', hd', hw'⟩ := interfaceCopyHistory_vertical_wall ch'
    (interfacePlanarSwap_history H P hP hψP hD) hlow' hvert' e' he' x k
    (fun z hz y hy => (hv z hz y hy).2)
  have htest : (∃ y ∈ axisDefectSupport 2 e.1.1.1 H.lower.finalState.1, sqStarDist x y ≤ 2) ∧
      (k = 0 ∨ ∃ y ∈ axisDefectSupport 2 e.1.1.1 H.lower.finalState.1,
        sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2) :=
    ⟨nbhd2_exists_dist e.1.2.2.2.1 hx, Or.inr (nbhd2_exists_dist e.1.2.2.2.1 hnext)⟩
  have hi := hw.mpr htest
  have hi' := hw'.mpr (by
    change (∃ y ∈ axisDefectSupport 2 e'.1.1 (H.lower.rebaseFinal _), sqStarDist x y ≤ 2) ∧
      (k = 0 ∨ ∃ y ∈ axisDefectSupport 2 e'.1.1 (H.lower.rebaseFinal _),
        sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2)
    rw [hsupport]
    exact htest)
  have heq : verticalWallRow φ.1 x (kindWall k) = verticalWallRow ψ.1 x (kindWall k) := by
    have heq := planarHistory_referenceEq_of_commonFootprint 2
      (planarHistory_reference φ hφ).spin (planarHistory_reference ψ hψ).spin
      (planarHistory_reference_orders _).2.2 (planarHistory_reference_orders _).2.2
      ((planarHistory_reference φ hφ).ends 2) ((planarHistory_reference ψ hψ).ends 2) _
      ((hD e).trans hψP)
    apply verticalWallRow_eq_of_columnHeights_eq
    · apply SosFinitePlanarHistory.columnHeight_eq_of_column_eq
      intro l
      exact heq (x.1, x.2, l) hx
    · apply SosFinitePlanarHistory.columnHeight_eq_of_column_eq
      intro l
      exact heq ((verticalNeighbor x (kindWall k)).1, (verticalNeighbor x (kindWall k)).2, l) hnext
  refine ⟨?_, ?_, verticalWallRow φ.1 x (kindWall k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [familyPieces_row_origins]
    refine ⟨z, hz, Or.inr ?_⟩
    rw [hH]
    exact ⟨d, hd, _, hi, hk, rfl⟩
  · rw [familyPieces_row_origins]
    refine ⟨z', hz', Or.inr ?_⟩
    rw [hH']
    exact ⟨d', hd', _, hi', hk, rfl⟩
  · rw [projectedVerticalWall_slotRep φ hφ hG x (kindWall k)]
    ext t
    simp only [projectedPieceTiles, Finset.mem_image]
  · rw [projectedVerticalWall_slotRep ψ hψ hG' x (kindWall k), ← heq]
    ext t
    simp only [projectedPieceTiles, Finset.mem_image]
  · exact verticalWallRow_slotRep_length_eq_of_planarWall_eq φ hφ ψ hψ hG hG' x (kindWall k) heq
  · simp [rowClass, verticalWallRow]
  · exact verticalWallRow_subset hG hφ x (kindWall k)
  · rw [heq]
    exact verticalWallRow_subset hG' hψ x (kindWall k)
  · intro t ht
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
    let c : Cube := (x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1 - l)
    let j := verticalWallNormal (kindWall k)
    have hp : IsSurfacePlaquette φ.1 c j :=
      verticalWallRow_face hG hφ x (kindWall k) l (Finset.mem_range.mp hl)
    refine ⟨((c, j), true), hD e ?_, (verticalWallRow_tile φ.1 x (kindWall k) l).symm⟩
    change ((c, j), true) ∈ axisReferenceFootprint 2 φ.1
      (nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1))
    refine ⟨⟨?_, hp.1⟩, hx, ?_⟩
    · change φ.1 c ≠ φ.1 (c + TiltedIsing.unitVec j)
      rw [hp.1, hp.2]
      decide
    · change axisPlanePoint 2 (c + TiltedIsing.unitVec j) ∈ _
      rw [unitVec_verticalWallNormal x _ (kindWall k)]
      exact hnext

/-- Every actual third-stage row of either copied atom has a family row of
the same class and length in the other cover, via a common planar row. -/
theorem familyPieces_swap_vertical_rows_of_buffer
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (hG : IsGraphConfiguration φ.1) (hG' : IsGraphConfiguration ψ.1)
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
    let H' := interfacePlanarSwap_history H P hP hψP hD
    let A := interfaceCopyHistory ch H hlow hvert
    let A' := interfaceCopyHistory ch' H' hlow' hvert'
    let matchRows := fun J J' : StraightRow => ∃ K : StraightRow,
      projectedPieceTiles n a b (.inr J) = K.tiles.image (projectPeriodicTile n a b) ∧
      projectedPieceTiles n' a' b' (.inr J') = K.tiles.image (projectPeriodicTile n' a' b') ∧
      J.length = J'.length ∧ rowClass J = rowClass J' ∧
      (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 ∧
      (K.tiles : Set _) ⊆ SosLocalPlanarHistory.faceTile '' P
    (∀ (d : ↥A.verticalDefects) i, i.2 ≠ 0 → ThirdValid (axisDefectStackCoverSlots d.1) i →
      ∃ J', Sum.inr J' ∈ familyPieces B' ∧
        matchRows (verticalWallRow φ.1 (slotRep i.1) (kindWall i.2)) J') ∧
    (∀ (d' : ↥A'.verticalDefects) i', i'.2 ≠ 0 → ThirdValid (axisDefectStackCoverSlots d'.1) i' →
      ∃ J, Sum.inr J ∈ familyPieces B ∧
        matchRows J (verticalWallRow ψ.1 (slotRep i'.1) (kindWall i'.2))) := by
  let H' := interfacePlanarSwap_history H P hP hψP hD
  have hpre (e' : ↥H'.vertical) :
      ∃ e : ↥H.vertical, axisDefectSupport 2 e'.1.1.1 H'.lower.finalState.1 =
        axisDefectSupport 2 e.1.1.1 H.lower.finalState.1 := by
    have he' : e'.1 ∈ interfacePlanarSwap_family H P hP hψP hD := e'.2
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp he'
    refine ⟨e, ?_⟩
    change axisDefectSupport 2 e'.1.1.1 (H.lower.rebaseFinal _) = _
    rw [← he]
    exact interfacePlanarSwap_defect_support H P hP hψP e (hD e)
  have hnv (x : Square) (w : Fin 2) : sqStarDist x (verticalNeighbor x w) ≤ 2 := by
    fin_cases w <;> simp [sqStarDist_eq_supDist, verticalNeighbor]
  have hbuf (e : ↥H.vertical) (x : Square)
      (hx : x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1)) :
      x ∈ ch.V 2 ∩ ch'.V 2 ∧ ∀ w : Fin 2, verticalNeighbor x w ∈ ch.V 2 ∩ ch'.V 2 := by
    exact ⟨buffer e x hx x (by simp [sqStarDist_eq_supDist]),
      fun w => buffer e x hx _ (hnv x w)⟩
  have hend (e : ↥H.vertical) (x : Square) (k : Fin 3)
      (hx : x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1))
      (hy : verticalNeighbor x (kindWall k) ∈
        nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1)) :
      ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
        sqStarDist z y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact buffer e _ hx
    · rw [Finset.mem_singleton.mp hz]
      exact buffer e _ hy
  dsimp only
  constructor
  · intro d i hk hi
    obtain ⟨e, x, hx, hq, hnext⟩ :=
      interfaceCopyHistory_vertical_slot_exists_lift_of_buffer ch H hlow hvert d
        (fun e x hx => ⟨(hbuf e x hx).1.1, fun w => ((hbuf e x hx).2 w).1⟩) i hk hi
    obtain ⟨_, hJ', hm⟩ := familyPieces_swap_vertical_of_planar_slot
      hG hG' ch ch' H P hP hψP hD hlow hvert hlow' hvert' B B' z hz z' hz' hH hH'
      e x i.2 hk hx hnext (hend e x i.2 hx hnext)
    rw [hq] at hm
    exact ⟨_, hJ', hm⟩
  · intro d' i' hk hi
    obtain ⟨e', x, hx, hq, hnext⟩ :=
      interfaceCopyHistory_vertical_slot_exists_lift_of_buffer ch' H' hlow' hvert' d'
        (by
          intro e' x hx
          obtain ⟨e, he⟩ := hpre e'
          rw [he] at hx
          exact ⟨(hbuf e x hx).1.2, fun w => ((hbuf e x hx).2 w).2⟩) i' hk hi
    obtain ⟨e, he⟩ := hpre e'
    rw [he] at hx hnext
    obtain ⟨hJ, _, hm⟩ := familyPieces_swap_vertical_of_planar_slot
      hG hG' ch ch' H P hP hψP hD hlow hvert hlow' hvert' B B' z hz z' hz' hH hH'
      e x i'.2 hk hx hnext (hend e x i'.2 hx hnext)
    rw [hq] at hm
    exact ⟨_, hJ, hm⟩

end
end TiltedIsing.Impl.Interface
