-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityActualPieces
public import TiltedIsing.Impl.Sos.SmallLocalityWitnessChoices

/-! # Projecting the transported physical incidence faces

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The quotient tile of an oriented reference face is its
geometric plaquette projection. It is independent of the proof that the
face lies on a particular reference, so equal physical slices have equal
quotient tile encodings across reference changes.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance sliceImagesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Geometric quotient lozenge of a physical face, with its normal direction retained. -/
def sosLocalityFacePeriodicTile (n Θ₁ Θ₂ : ℕ+) (q : OrientedReferenceFace) :
    PeriodicTile n Θ₁ Θ₂ :=
  projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge q.1.1 q.1.2)

/-- A reference-face orbit has the geometric quotient tile of every one of its physical
representatives. No reference-dependent choice of lift remains in the conclusion. -/
theorem sosSmallLocality_tileMap_eq_face {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.1)
    (ht : t.1 = quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q) :
    sosStackCoverTileToPeriodicTile (hφ := hφ) t = sosLocalityFacePeriodicTile n Θ₁ Θ₂ q := by
  let F := physicalFootprintReference φ hφ
  let a := sosWitnessFaceLift (hφ := hφ) t
  let b : SurfacePlaquette φ.1 := ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩
  have horbit := (sosWitnessFaceLift_orbit (hφ := hφ) t).trans ht
  have hp : a.1.1 - q.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hc := congrArg (fun x => x.1.1) horbit
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hj : a.1.2 = q.1.2 := congrArg (fun x => x.1.2) horbit
  have he : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 a) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 b) := by
    apply (F.projectFace_eq_iff a b).mpr
    exact ⟨a.1.1 - q.1.1, hp, by dsimp [b]; abel, hj⟩
  exact he

/-- The quotient encoding of every actual candidate slice is the image of its literal
physical face set. This formula works on either reference carrier. -/
theorem sosSmallLocality_occurrenceImage_eq_faces {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ}
    {C : (historyOverlapGraph h).ConnectedComponent} (i : SosStackCoverPieceIndex h C) :
    ((sosStackCoverOccurrenceTiles i).image
      (sosStackCoverTileToPeriodicTile (hφ := hφ)) : Set _) =
      sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' sosStackCoverOccurrenceFaces i := by
  ext u
  constructor
  · intro hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, q, hq, hqt⟩ := Finset.mem_filter.mp ht
    have hqφ : q ∈ orientedReferenceFaces φ.1 := by
      cases i with
      | inl a => exact hq.1.1
      | inr g => exact hq.1.2
    exact ⟨q, hq, (sosSmallLocality_tileMap_eq_face t q hqφ hqt.symm).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqφ : q ∈ orientedReferenceFaces φ.1 := by
      cases i with
      | inl a => exact hq.1.1
      | inr g => exact hq.1.2
    let t : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, q, hqφ, rfl⟩
    exact Finset.mem_image.mpr ⟨t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, rfl⟩,
      sosSmallLocality_tileMap_eq_face t q hqφ rfl⟩

/-- Base-component tile patterns are likewise the geometric image of their full physical
carried footprints, including every inherited period identification. -/
theorem sosSmallLocality_componentTiles_eq_faces {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (sosStackCoverComponentPeriodicTiles h C : Set _) =
      sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' Interface.historyFootprint h C := by
  ext u
  constructor
  · intro hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, q, hq, hqt⟩ := Finset.mem_filter.mp ht
    exact ⟨q, hq, (sosSmallLocality_tileMap_eq_face t q
      (historyFootprint_subset h C hq) hqt.symm).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqφ := historyFootprint_subset h C hq
    let t : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, q, hqφ, rfl⟩
    exact Finset.mem_image.mpr ⟨t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, rfl⟩,
      sosSmallLocality_tileMap_eq_face t q hqφ rfl⟩

/-- The actual bijection of nonempty incidence pieces preserves every quotient slice tile,
without an assumption about the choices of planar row representatives. -/
theorem sosSmallLocality_actualPieceEquiv_image
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P) (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (i : SosStackCoverActualPieceIndex X.history X.component) :
    projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces X.history X.component i) =
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces
        (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP).history
        (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X P hfoot hψP).component
        (sosSmallLocality_actualPieceEquiv (hψ := hψ) X P hfoot hψP i)) := by
  rw [sosStackCoverComponentPeriodicPieces, sosStackCoverComponentPeriodicPieces,
    ← sosStackCoverActualPieceRow_occurrence_eq, ← sosStackCoverActualPieceRow_occurrence_eq]
  apply Finset.coe_injective
  rw [sosSmallLocality_occurrenceImage_eq_faces, sosSmallLocality_occurrenceImage_eq_faces,
    sosSmallLocality_actualPieceEquiv_faces]

end
end TiltedIsing.Impl.Sos
end
