-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySliceTranslation
public import TiltedIsing.Impl.Sos.SmallLocalityActualReferenceSlices

/-! # Nonempty face-slice presentation of the actual stack cover

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The source indices with their 5-by-5 slot lists are
exactly the nonempty physical slices. Membership in a slot list follows
from any face of that slice, so the presentation discards no source test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The normal relabelling of inner slices is its own inverse. -/
theorem sosLocality_innerNormal_involutive (j : Fin 3) :
    sosInnerPieceNormal (sosInnerPieceNormal j) = j := by
  fin_cases j <;> simp [sosInnerPieceNormal]

/-- The actual outer piece index is exactly its nonempty physical slice. -/
def sosLocality_outerSlicePresentation (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosStackCoverActualOuterPieceIndex X.history X.component ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 (historyOuterFootprint X.history) where
  toFun a := ⟨a.1.1, (sosSmallLocality_occurrence_nonempty_iff (Sum.inl a.1)).mp a.2⟩
  invFun a := by
    have hs : a.1.2.1 ∈ axisDefectStackCoverSlots a.1.1.1 := by
      obtain ⟨q,hq⟩ := a.2
      rw [← hq.2.2]
      exact axisDefectStackCoverSlot_mem_of_nbhd2 a.1.1.1
        (X.history.outerSupportsNonempty a.1.1.1 a.1.1.2) _ hq.1.2.1
    let b : SosStackCoverOuterOccurrence X.history X.component :=
      ⟨a.1,X.allDefectsInComponent _,hs⟩
    exact ⟨b,(sosSmallLocality_occurrence_nonempty_iff (Sum.inl b)).mpr a.2⟩
  left_inv a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl

/-- Inner slices retain the common-original-reference test and their own
transverse quotient. The only relabelling is the fixed normal permutation. -/
def sosLocality_innerSlicePresentation (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosStackCoverActualInnerPieceIndex X.history X.component ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 1
        (fun g => historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1) where
  toFun a := ⟨(a.1.1.1,a.1.1.2.1,sosInnerPieceNormal a.1.1.2.2),
    (sosSmallLocality_occurrence_nonempty_iff (Sum.inr a.1)).mp a.2⟩
  invFun a := by
    have hs : a.1.2.1 ∈ axisDefectStackCoverSlots a.1.1.1 := by
      obtain ⟨q,hq⟩ := a.2
      rw [← hq.2.2]
      exact axisDefectStackCoverSlot_mem_of_nbhd2 a.1.1.1
        (X.history.innerSupportsNonempty a.1.1.1 a.1.1.2) _ hq.1.1.2.1
    let b : SosStackCoverInnerOccurrence X.history X.component :=
      ⟨(a.1.1,a.1.2.1,sosInnerPieceNormal a.1.2.2),X.allDefectsInComponent _,hs⟩
    refine ⟨b,(sosSmallLocality_occurrence_nonempty_iff (Sum.inr b)).mpr ?_⟩
    obtain ⟨q,hq⟩ := a.2
    refine ⟨q,hq.1,?_,hq.2.2⟩
    exact hq.2.1.trans (sosLocality_innerNormal_involutive _).symm
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change (_,_,sosInnerPieceNormal (sosInnerPieceNormal a.1.1.2.2)) = _
    rw [sosLocality_innerNormal_involutive]
  right_inv a := by
    apply Subtype.ext
    change (_,_,sosInnerPieceNormal (sosInnerPieceNormal a.1.2.2)) = _
    rw [sosLocality_innerNormal_involutive]

/-- The outer presentation preserves its complete physical face set. -/
theorem sosLocality_outerSlicePresentation_faces
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (a : SosStackCoverActualOuterPieceIndex X.history X.component) :
    sosLocalityPhysicalSlice 0 (historyOuterFootprint X.history)
        (sosLocality_outerSlicePresentation X a).1 =
      sosStackCoverOccurrenceFaces (Sum.inl a.1) := rfl

/-- The inner presentation preserves its common-reference physical face set. -/
theorem sosLocality_innerSlicePresentation_faces
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (a : SosStackCoverActualInnerPieceIndex X.history X.component) :
    sosLocalityPhysicalSlice 1
        (fun g => historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1)
        (sosLocality_innerSlicePresentation X a).1 =
      sosStackCoverOccurrenceFaces (Sum.inr a.1) := rfl

end
end TiltedIsing.Impl.Sos
end
