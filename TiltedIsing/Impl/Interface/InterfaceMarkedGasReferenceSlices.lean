-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasReferencePatchTransport
public import TiltedIsing.Impl.Sos.MixedEnvelopesIsolation
public import TiltedIsing.Impl.Sos.SmallLocalitySliceImages

/-! # Projected lower-cover slices under reference transport -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- The incidence equivalence on isolated lower histories preserves projected slices. -/
theorem interfaceLower_projectedSlices_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (hψ : IsMonotoneSurface ψ.1)
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hN : historyFootprint a.history.lower C ⊆ orientedReferenceFaces ψ.1) :
    let h := a.history.lower
    let X : SosSingleComponentHistory n Θ₁ Θ₂ φ
        hφ :=
      ⟨sosSelectedTwoStepHistory h (fun D => D = C),
        sosEnlargedIsolatedComponent h C, sosEnlargedIsolatedComponent_mem h C⟩
    let P := historyFootprint h C
    let Y := sosPositiveLocality_componentHistoryTransport (hψ := hψ) X P
      (sosEnlargedIsolatedComponent_footprint h C) hN
    Set.range (fun i : SosStackCoverActualPieceIndex h C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex Y.history Y.component =>
      projectedPieceTiles n Θ₁ Θ₂
        (sosStackCoverComponentPeriodicPieces Y.history Y.component j)) := by
  dsimp only
  let h := a.history.lower
  let X : SosSingleComponentHistory n Θ₁ Θ₂ φ
      hφ :=
    ⟨sosSelectedTwoStepHistory h (fun D => D = C),
      sosEnlargedIsolatedComponent h C, sosEnlargedIsolatedComponent_mem h C⟩
  let P := historyFootprint h C
  have hfoot : sosSingleComponentFootprint X = P := sosEnlargedIsolatedComponent_footprint h C
  let Y := sosPositiveLocality_componentHistoryTransport (hψ := hψ) X P hfoot hN
  let e := sosSmallLocality_actualPieceEquiv (hψ := hψ) X P hfoot hN
  have hiso := sosIsolatedOccurrence_range h C
  have hfirst : Set.range (fun i : SosStackCoverActualPieceIndex h C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces h C i)) =
      Set.range (fun i : SosStackCoverActualPieceIndex X.history X.component =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces X.history X.component i)) := by
    simpa only [sosStackCoverComponentPeriodicPieces, ← sosStackCoverActualPieceRow_occurrence_eq] using hiso
  refine hfirst.trans ?_
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, (sosSmallLocality_actualPieceEquiv_image (hψ := hψ) X P hfoot hN i).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, sosSmallLocality_actualPieceEquiv_image (hψ := hψ) X P hfoot hN i⟩

/-- Assembling the transported lower histories preserves their isolated components. -/
theorem interfaceLower_assembledIsolation_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (hψ : IsMonotoneSurface ψ.1)
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hN : P ⊆ orientedReferenceFaces ψ.1) :
    let H := interfaceComponentsTransportLowerHistory a hψ
      P ha hN
    let D := interfaceComponentsTransportLowerComponentEquiv a hψ
      P ha hN C
    let X : SosSingleComponentHistory n Θ₁ Θ₂ φ
        hφ :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun E => E = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let Y := sosPositiveLocality_componentHistoryTransport
      (hψ := hψ) X (historyFootprint a.history.lower C)
      (sosEnlargedIsolatedComponent_footprint a.history.lower C)
      (fun _ h => hN (ha (interfaceProposedGroup_lowerFootprint_subset a C h)))
    (sosGrouping_componentHistory H D).1 = Y.history := by
  dsimp only
  let I := interfaceProposedLowerComponentFinset a
  let Xs := interfaceComponentsLowerComponentTransport (ψ := ψ)
    (hψ := hψ) a P ha hN
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ)
    a P ha hN
  let i : {D // D ∈ I} := ⟨C, interfaceComponentsTransportLowerComponent_mem a C⟩
  change sosGrouping_insertedRestriction I Xs hd i = _
  rw [sosGrouping_insertedRestriction_eq]
  apply sosGrouping_connectedIsolation_eq
  change (historyOverlapGraph (sosPositiveLocality_historyTransport
    (hφ := hφ) (hψ := hψ)
    (interfaceLocalityLowerSOSCarrier a C) (historyFootprint a.history.lower C)
    (interfaceLocalityLowerSOSCarrier_footprint a C) _)).Connected
  exact (sosPositiveLocality_historyOverlapGraphIso
    (hφ := hφ) (hψ := hψ)
    (interfaceLocalityLowerSOSCarrier a C) (historyFootprint a.history.lower C)
    (interfaceLocalityLowerSOSCarrier_footprint a C) _).connected_iff.mp
    (sosGrouping_singleComponent_connected a.history.lower C)

/-- The cover of an assembled lower component has the same range of projected
incidence slices after transport, using only the cover projection specification. -/
theorem interfaceLower_assembledSlices_of_referenceTransport
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (hψ : IsMonotoneSurface ψ.1)
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (P : Set OrientedReferenceFace) (ha : interfaceProposedGroupFootprint a ⊆ P)
    (hN : P ⊆ orientedReferenceFaces ψ.1) :
    let H := interfaceComponentsTransportLowerHistory a hψ
      P ha hN
    let D := interfaceComponentsTransportLowerComponentEquiv a hψ
      P ha hN C
    Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex H D =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces H D j)) := by
  dsimp only
  let H := interfaceComponentsTransportLowerHistory a hψ
    P ha hN
  let D := interfaceComponentsTransportLowerComponentEquiv a hψ
    P ha hN C
  let X : SosSingleComponentHistory n Θ₁ Θ₂ φ
      hφ :=
    ⟨sosSelectedTwoStepHistory a.history.lower (fun E => E = C),
      sosEnlargedIsolatedComponent a.history.lower C,
      sosEnlargedIsolatedComponent_mem a.history.lower C⟩
  let Y := sosPositiveLocality_componentHistoryTransport
    (hψ := hψ) X (historyFootprint a.history.lower C)
    (sosEnlargedIsolatedComponent_footprint a.history.lower C)
    (fun _ h => hN (ha (interfaceProposedGroup_lowerFootprint_subset a C h)))
  let Z : SosSingleComponentHistory n Θ₁ Θ₂ ψ
      hψ :=
    ⟨sosSelectedTwoStepHistory H (fun E => E = D), sosEnlargedIsolatedComponent H D,
      sosEnlargedIsolatedComponent_mem H D⟩
  have hZY : Z = Y := sosPositiveLocality_singleComponentHistory_ext_of_history_eq
    (interfaceLower_assembledIsolation_of_referenceTransport hψ a C P ha hN)
  have hiso := sosIsolatedOccurrence_range H D
  have hlast : Set.range (fun j : SosStackCoverActualPieceIndex H D =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces H D j)) =
      Set.range (fun j : SosStackCoverActualPieceIndex Z.history Z.component =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces Z.history Z.component j)) := by
    simpa only [sosStackCoverComponentPeriodicPieces, ← sosStackCoverActualPieceRow_occurrence_eq] using hiso
  have hfirst := interfaceLower_projectedSlices_of_referenceTransport hψ a C
    (fun _ h => hN (ha (interfaceProposedGroup_lowerFootprint_subset a C h)))
  change Set.range (fun i : SosStackCoverActualPieceIndex a.history.lower C =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces a.history.lower C i)) =
    Set.range (fun j : SosStackCoverActualPieceIndex H D =>
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces H D j))
  rw [hZY] at hlast
  exact hfirst.trans hlast.symm

end
end TiltedIsing.Impl.Interface
