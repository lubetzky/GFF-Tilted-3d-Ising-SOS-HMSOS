-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistoryTranslation
public import TiltedIsing.Impl.Sos.SmallLocalityWitnessTranslation

/-! # Spatial translation of actual SOS stack-cover incidence slices -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
  (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)

abbrev SosPeriodicOuterMember :=
  {x : HistoryOuterDefect h // Sum.inl x ∈ C.supp}

abbrev SosPeriodicInnerMember :=
  {x : HistoryInnerDefect h // Sum.inr x ∈ C.supp}

def sosPeriodicOuterSlice :
    SosStackCoverActualOuterPieceIndex h C ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := a) (Θ₂ := b) 0
        (fun x : SosPeriodicOuterMember h C => historyOuterFootprint h x.1) where
  toFun x := ⟨(⟨x.1.1.1, x.1.2.1⟩, x.1.1.2),
    (sosSmallLocality_occurrence_nonempty_iff (Sum.inl x.1)).mp x.2⟩
  invFun x := by
    have hs : x.1.2.1 ∈ axisDefectStackCoverSlots x.1.1.1.1 := by
      obtain ⟨q,hq⟩ := x.2
      rw [← hq.2.2]
      exact axisDefectStackCoverSlot_mem_of_nbhd2 x.1.1.1.1
        (h.outerSupportsNonempty x.1.1.1.1 x.1.1.1.2) _ hq.1.2.1
    let y : SosStackCoverOuterOccurrence h C := ⟨(x.1.1.1,x.1.2),x.1.1.2,hs⟩
    exact ⟨y,(sosSmallLocality_occurrence_nonempty_iff (Sum.inl y)).mpr x.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

def sosPeriodicInnerSlice :
    SosStackCoverActualInnerPieceIndex h C ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := a) (Θ₂ := b) 1
        (fun x : SosPeriodicInnerMember h C => historyInnerFootprint h x.1 ∩ orientedReferenceFaces φ.1) where
  toFun x := ⟨(⟨x.1.1.1,x.1.2.1⟩,x.1.1.2.1,sosInnerPieceNormal x.1.1.2.2),
    (sosSmallLocality_occurrence_nonempty_iff (Sum.inr x.1)).mp x.2⟩
  invFun x := by
    have hs : x.1.2.1 ∈ axisDefectStackCoverSlots x.1.1.1.1 := by
      obtain ⟨q,hq⟩ := x.2
      rw [← hq.2.2]
      exact axisDefectStackCoverSlot_mem_of_nbhd2 x.1.1.1.1
        (h.innerSupportsNonempty x.1.1.1.1 x.1.1.1.2) _ hq.1.1.2.1
    let y : SosStackCoverInnerOccurrence h C :=
      ⟨(x.1.1.1,x.1.2.1,sosInnerPieceNormal x.1.2.2),x.1.1.2,hs⟩
    refine ⟨y,(sosSmallLocality_occurrence_nonempty_iff (Sum.inr y)).mpr ?_⟩
    obtain ⟨q,hq⟩ := x.2
    exact ⟨q,hq.1,hq.2.1.trans (sosLocality_innerNormal_involutive _).symm,hq.2.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (_,_,sosInnerPieceNormal (sosInnerPieceNormal x.1.1.2.2)) = _
    rw [sosLocality_innerNormal_involutive]
  right_inv x := by
    apply Subtype.ext
    change (_,_,sosInnerPieceNormal (sosInnerPieceNormal x.1.2.2)) = _
    rw [sosLocality_innerNormal_involutive]

private theorem outerSlice_faces (x : SosStackCoverActualOuterPieceIndex h C) :
    sosLocalityPhysicalSlice 0 (fun y : SosPeriodicOuterMember h C => historyOuterFootprint h y.1)
      (sosPeriodicOuterSlice h C x).1 =
      sosStackCoverOccurrenceFaces (Sum.inl x.1) := rfl

private theorem innerSlice_faces (x : SosStackCoverActualInnerPieceIndex h C) :
    sosLocalityPhysicalSlice 1
      (fun y : SosPeriodicInnerMember h C => historyInnerFootprint h y.1 ∩ orientedReferenceFaces φ.1)
      (sosPeriodicInnerSlice h C x).1 =
      sosStackCoverOccurrenceFaces (Sum.inr x.1) := rfl

variable (v : Cube)
local notation "h'" => sosLocalityHistoryShift v h
local notation "g" => sosLocalityHistoryShift_graphIso v h
local notation "C'" => SimpleGraph.Iso.connectedComponentEquiv (sosLocalityHistoryShift_graphIso v h) C

theorem sosPeriodicComponentMember_shift (d : HistoryDefect h) :
    g d ∈ (C').supp ↔ d ∈ C.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
  exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := g)

def sosPeriodicOuterMemberShift : SosPeriodicOuterMember h C ≃ SosPeriodicOuterMember h' C' :=
  (sosLocalityHistoryShift_outerEquiv v h).subtypeEquiv fun x =>
    (sosPeriodicComponentMember_shift h C v (.inl x)).symm

def sosPeriodicInnerMemberShift : SosPeriodicInnerMember h C ≃ SosPeriodicInnerMember h' C' :=
  (sosLocalityHistoryShift_innerEquiv v h).subtypeEquiv fun x =>
    (sosPeriodicComponentMember_shift h C v (.inr x)).symm

def sosPeriodicOuterSliceShift :=
  sosLocalityFaceSliceShiftEquiv (n := n) (Θ₁ := a) (Θ₂ := b) 0 v
    (fun x : SosPeriodicOuterMember h C => historyOuterFootprint h x.1)
    (fun x : SosPeriodicOuterMember h' C' => historyOuterFootprint h' x.1)
    (sosPeriodicOuterMemberShift h C v) (fun x => sosLocalityHistoryShift_outerFootprint v h x.1)

def sosPeriodicInnerSliceShift :=
  sosLocalityFaceSliceShiftEquiv (n := n) (Θ₁ := a) (Θ₂ := b) 1 v
    (fun x : SosPeriodicInnerMember h C => historyInnerFootprint h x.1 ∩ orientedReferenceFaces φ.1)
    (fun x : SosPeriodicInnerMember h' C' => historyInnerFootprint h' x.1 ∩
      orientedReferenceFaces (sosLocalitySurfaceShift v φ).1)
    (sosPeriodicInnerMemberShift h C v) (fun x => sosLocalityHistoryShift_innerCommonFootprint v h x.1)

/-- Spatial translation bijects the actual retained incidence indices of
every base component in a complete periodic history. -/
def sosPeriodicStackCoverSliceShift :
    SosStackCoverActualPieceIndex h C ≃ SosStackCoverActualPieceIndex h' C' :=
  Equiv.sumCongr
    ((sosPeriodicOuterSlice h C).trans ((sosPeriodicOuterSliceShift h C v).trans (sosPeriodicOuterSlice h' C').symm))
    ((sosPeriodicInnerSlice h C).trans ((sosPeriodicInnerSliceShift h C v).trans (sosPeriodicInnerSlice h' C').symm))

/-- The actual incidence slices in the translated stack cover carry
all their original physical faces by the common spatial translation. -/
theorem sosPeriodicStackCoverSliceShift_faces (i : SosStackCoverActualPieceIndex h C) :
    sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate (sosPeriodicStackCoverSliceShift h C v i)) =
      sosLocalityFaceShift v ⁻¹' sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) := by
  cases i with
  | inl x =>
    let E := sosPeriodicOuterSlice h' C'
    let S := sosPeriodicOuterSliceShift h C v
    let z := S (sosPeriodicOuterSlice h C x)
    change sosStackCoverOccurrenceFaces (Sum.inl (E.symm z).1) =
      sosLocalityFaceShift v ⁻¹' sosStackCoverOccurrenceFaces (Sum.inl x.1)
    rw [← outerSlice_faces h' C', ← outerSlice_faces h C]
    change sosLocalityPhysicalSlice 0 _ (E (E.symm z)).1 = _
    rw [E.apply_symm_apply]
    exact sosLocalityFaceSliceShiftEquiv_faces 0 v _ _ _ _ _
  | inr x =>
    let E := sosPeriodicInnerSlice h' C'
    let S := sosPeriodicInnerSliceShift h C v
    let z := S (sosPeriodicInnerSlice h C x)
    change sosStackCoverOccurrenceFaces (Sum.inr (E.symm z).1) =
      sosLocalityFaceShift v ⁻¹' sosStackCoverOccurrenceFaces (Sum.inr x.1)
    rw [← innerSlice_faces h' C', ← innerSlice_faces h C]
    change sosLocalityPhysicalSlice 1 _ (E (E.symm z)).1 = _
    rw [E.apply_symm_apply]
    exact sosLocalityFaceSliceShiftEquiv_faces 1 v _ _ _ _ _

/-- Project the actual incidence slice equivalence to quotient tiles. -/
theorem sosPeriodicStackCoverSliceShift_tiles (i : SosStackCoverActualPieceIndex h C) :
    projectedPieceTiles n a b
        (sosStackCoverComponentPeriodicPieces h' C' (sosPeriodicStackCoverSliceShift h C v i)) =
      (projectedPieceTiles n a b (sosStackCoverComponentPeriodicPieces h C i)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
  rw [sosStackCoverComponentPeriodicPieces, sosStackCoverComponentPeriodicPieces,
    ← sosStackCoverActualPieceRow_occurrence_eq, ← sosStackCoverActualPieceRow_occurrence_eq]
  apply Finset.coe_injective
  rw [Finset.coe_image (f := sosPeriodicTileTranslate n a b (-diagProj v)),
    sosSmallLocality_occurrenceImage_eq_faces, sosSmallLocality_occurrenceImage_eq_faces,
    sosPeriodicStackCoverSliceShift_faces]
  exact sosPeriodicFaceTiles_shift v _

end
end TiltedIsing.Impl.Transfer
end
