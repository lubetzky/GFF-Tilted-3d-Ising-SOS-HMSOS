-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySlicePresentation
public import TiltedIsing.Impl.Sos.SmallLocalityComponentWitness

/-! # Translation of actual selected incidence rows

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The explicit complete-history translation induces a
bijection of the nonempty incidence pieces. A common diagonal translation
leaves every projected slice unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Translate a complete one-component history and its actual component. -/
def sosLocalitySingleHistoryShift (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosSingleComponentHistory n Θ₁ Θ₂ (sosLocalitySurfaceShift v φ)
      (sosLocalitySurfaceShift_monotone v φ hφ) := by
  let g := sosLocalityHistoryShift_graphIso v X.history
  refine ⟨sosLocalityHistoryShift v X.history,g.connectedComponentEquiv X.component,?_⟩
  intro d
  have hd := X.allDefectsInComponent (g.symm d)
  have hh : g (g.symm d) ∈ (g.connectedComponentEquiv X.component).supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd
  simpa only [g.apply_symm_apply] using hh

/-- The common-original-reference part of each inner footprint translates
with the same physical shift as its intermediate footprint. -/
theorem sosLocalityHistoryShift_innerCommonFootprint (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (a : HistoryInnerDefect h) :
    historyInnerFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_innerEquiv v h a) ∩
        orientedReferenceFaces (sosLocalitySurfaceShift v φ).1 =
      sosLocalityFaceShift v ⁻¹' (historyInnerFootprint h a ∩ orientedReferenceFaces φ.1) := by
  rw [sosLocalityHistoryShift_innerFootprint]
  ext q
  simp only [Set.mem_inter_iff,Set.mem_preimage,sosLocalitySurfaceShift_face_iff]

/-- Nonempty actual outer incidence slices are translated bijectively. -/
def sosLocality_outerPieceShiftEquiv (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosStackCoverActualOuterPieceIndex X.history X.component ≃
      SosStackCoverActualOuterPieceIndex (sosLocalitySingleHistoryShift v X).history
        (sosLocalitySingleHistoryShift v X).component :=
  (sosLocality_outerSlicePresentation X).trans
    ((sosLocalityFaceSliceShiftEquiv 0 v _ _ (sosLocalityHistoryShift_outerEquiv v X.history)
      (sosLocalityHistoryShift_outerFootprint v X.history)).trans
      (sosLocality_outerSlicePresentation (sosLocalitySingleHistoryShift v X)).symm)

/-- Nonempty actual inner incidence slices are translated bijectively in
their separate transverse quotient. -/
def sosLocality_innerPieceShiftEquiv (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosStackCoverActualInnerPieceIndex X.history X.component ≃
      SosStackCoverActualInnerPieceIndex (sosLocalitySingleHistoryShift v X).history
        (sosLocalitySingleHistoryShift v X).component :=
  (sosLocality_innerSlicePresentation X).trans
    ((sosLocalityFaceSliceShiftEquiv 1 v _ _ (sosLocalityHistoryShift_innerEquiv v X.history)
      (sosLocalityHistoryShift_innerCommonFootprint v X.history)).trans
      (sosLocality_innerSlicePresentation (sosLocalitySingleHistoryShift v X)).symm)

/-- Translate the whole actual stack-cover index, retaining the outer/inner tag. -/
def sosLocality_pieceShiftEquiv (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosStackCoverActualPieceIndex X.history X.component ≃
      SosStackCoverActualPieceIndex (sosLocalitySingleHistoryShift v X).history
        (sosLocalitySingleHistoryShift v X).component :=
  Equiv.sumCongr (sosLocality_outerPieceShiftEquiv v X) (sosLocality_innerPieceShiftEquiv v X)

/-- Outer incidence transport preserves the translated physical slice. -/
theorem sosLocality_outerPieceShiftEquiv_faces (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (a : SosStackCoverActualOuterPieceIndex X.history X.component) :
    sosStackCoverOccurrenceFaces (Sum.inl (sosLocality_outerPieceShiftEquiv v X a).1) =
      sosLocalityFaceShift v ⁻¹' sosStackCoverOccurrenceFaces (Sum.inl a.1) := by
  let Y := sosLocalitySingleHistoryShift v X
  let E := sosLocality_outerSlicePresentation Y
  let T := sosLocalityFaceSliceShiftEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 v
    (historyOuterFootprint X.history) (historyOuterFootprint (sosLocalityHistoryShift v X.history))
    (sosLocalityHistoryShift_outerEquiv v X.history) (sosLocalityHistoryShift_outerFootprint v X.history)
  let z := T (sosLocality_outerSlicePresentation X a)
  change sosStackCoverOccurrenceFaces (Sum.inl (E.symm z).1) = _
  calc
    _ = sosLocalityPhysicalSlice 0 (historyOuterFootprint Y.history) (E (E.symm z)).1 :=
      (sosLocality_outerSlicePresentation_faces Y (E.symm z)).symm
    _ = sosLocalityPhysicalSlice 0 (historyOuterFootprint Y.history) z.1 :=
      congrArg (fun k : SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0
        (historyOuterFootprint Y.history) => sosLocalityPhysicalSlice 0 (historyOuterFootprint Y.history) k.1)
        (E.apply_symm_apply z)
    _ = sosLocalityFaceShift v ⁻¹' sosLocalityPhysicalSlice 0 (historyOuterFootprint X.history)
        (sosLocality_outerSlicePresentation X a).1 :=
      sosLocalityFaceSliceShiftEquiv_faces 0 v _ _ _ _ _
    _ = _ := congrArg (Set.preimage (sosLocalityFaceShift v))
      (sosLocality_outerSlicePresentation_faces X a)

/-- Inner incidence transport preserves the translated common-reference slice. -/
theorem sosLocality_innerPieceShiftEquiv_faces (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (a : SosStackCoverActualInnerPieceIndex X.history X.component) :
    sosStackCoverOccurrenceFaces (Sum.inr (sosLocality_innerPieceShiftEquiv v X a).1) =
      sosLocalityFaceShift v ⁻¹' sosStackCoverOccurrenceFaces (Sum.inr a.1) := by
  let Y := sosLocalitySingleHistoryShift v X
  let E := sosLocality_innerSlicePresentation Y
  let G := fun g => historyInnerFootprint Y.history g ∩
    orientedReferenceFaces (sosLocalitySurfaceShift v φ).1
  let T := sosLocalityFaceSliceShiftEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 1 v
    (fun g => historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1) G
    (sosLocalityHistoryShift_innerEquiv v X.history) (sosLocalityHistoryShift_innerCommonFootprint v X.history)
  let z := T (sosLocality_innerSlicePresentation X a)
  change sosStackCoverOccurrenceFaces (Sum.inr (E.symm z).1) = _
  calc
    _ = sosLocalityPhysicalSlice 1 G (E (E.symm z)).1 :=
      (sosLocality_innerSlicePresentation_faces Y (E.symm z)).symm
    _ = sosLocalityPhysicalSlice 1 G z.1 :=
      congrArg (fun k : SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 1 G => sosLocalityPhysicalSlice 1 G k.1) (E.apply_symm_apply z)
    _ = sosLocalityFaceShift v ⁻¹' sosLocalityPhysicalSlice 1
        (fun g => historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1)
        (sosLocality_innerSlicePresentation X a).1 :=
      sosLocalityFaceSliceShiftEquiv_faces 1 v _ _ _ _ _
    _ = _ := congrArg (Set.preimage (sosLocalityFaceShift v))
      (sosLocality_innerSlicePresentation_faces X a)

/-- The actual piece equivalence translates every complete physical face slice. -/
theorem sosLocality_pieceShiftEquiv_faces (v : Cube)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (a : SosStackCoverActualPieceIndex X.history X.component) :
    sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate (sosLocality_pieceShiftEquiv v X a)) =
      sosLocalityFaceShift v ⁻¹' sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate a) := by
  cases a with
  | inl a => exact sosLocality_outerPieceShiftEquiv_faces v X a
  | inr a => exact sosLocality_innerPieceShiftEquiv_faces v X a

/-- The geometric quotient image of a face set is insensitive to common
diagonal lift ambiguity. -/
theorem sosLocalityFaceTile_image_diagonalPreimage (K : ℤ) (A : Set OrientedReferenceFace) :
    sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' (sosLocalityFaceShift (K,K,K) ⁻¹' A) =
      sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' A := by
  ext t
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨sosLocalityFaceShift (K,K,K) q,hq,
      sosLocalityFacePeriodicTile_diagonalShift n Θ₁ Θ₂ K q⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(sosLocalityFaceShift (K,K,K)).symm q,?_,?_⟩
    · simpa only [Set.mem_preimage,Equiv.apply_symm_apply] using hq
    · have he := sosLocalityFacePeriodicTile_diagonalShift n Θ₁ Θ₂ K
        ((sosLocalityFaceShift (K,K,K)).symm q)
      simpa only [Equiv.apply_symm_apply] using he.symm

/-- All actual projected incidence slices are unchanged by the common
diagonal shift. The row representatives need not themselves agree. -/
theorem sosLocality_pieceShiftEquiv_image (K : ℤ)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (a : SosStackCoverActualPieceIndex X.history X.component) :
    projectedPieceTiles n Θ₁ Θ₂
      (sosStackCoverComponentPeriodicPieces (sosLocalitySingleHistoryShift (K,K,K) X).history
        (sosLocalitySingleHistoryShift (K,K,K) X).component (sosLocality_pieceShiftEquiv (K,K,K) X a)) =
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces X.history X.component a) := by
  rw [sosStackCoverComponentPeriodicPieces,sosStackCoverComponentPeriodicPieces,
    ← sosStackCoverActualPieceRow_occurrence_eq,← sosStackCoverActualPieceRow_occurrence_eq]
  apply Finset.coe_injective
  rw [sosSmallLocality_occurrenceImage_eq_faces,sosSmallLocality_occurrenceImage_eq_faces,
    sosLocality_pieceShiftEquiv_faces,sosLocalityFaceTile_image_diagonalPreimage]

end
end TiltedIsing.Impl.Sos
end
