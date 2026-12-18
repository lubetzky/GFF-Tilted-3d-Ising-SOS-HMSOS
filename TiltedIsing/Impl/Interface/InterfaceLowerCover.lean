-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceThirdStageDefects
public import TiltedIsing.Impl.Sos.StackCoverTheorem
public import TiltedIsing.Impl.Sos.MixedEnvelopesFatGeometry

/-! # The lower stack cover of a base component, in terms of planar face tiles

Proposition 3.26 [`prop:interface-mixed-envelopes`]: the cover of a two-step history in `lem:sos-stack-cover`, with at most `CE` pieces for the total excess `E = E₁(C)+E₂(C)`, each tile belonging to at most fifty of the pieces.  This module restates `sosStackCover` for a component `C` of the lower history in terms of
the tile codes `faceTile` of the planar footprint `historyFootprint h C`, as a finite set of
pieces `lowerPieces h C`: exact tile cover, at most `75 E(C)` pieces, multiplicity at most `50`,
rows in the reference with injective quotient projection.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance lowerCoverTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The reference-face orbit of a monotone reference face determines its tile. -/
theorem tileMap_eq_faceTile (s : SosStackCoverTile n Θ₁ Θ₂ φ) {q : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces φ.1)
    (hs : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = s.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s = faceTile n Θ₁ Θ₂ q := by
  set ℓ := sosWitnessFaceLift (hφ := hφ) s with hℓ
  have hℓref : sosWitnessFaceOrientation ℓ ∈ orientedReferenceFaces φ.1 := by
    refine ⟨?_, ℓ.property.1⟩
    change φ.1 ℓ.val.1 ≠ φ.1 (ℓ.val.1 + TiltedIsing.unitVec ℓ.val.2)
    have := ℓ.property
    change φ.1 ℓ.val.1 = true ∧ φ.1 (ℓ.val.1 + TiltedIsing.unitVec ℓ.val.2) = false at this
    rw [this.1, this.2]; decide
  have horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosWitnessFaceOrientation ℓ) = s.1 := sosWitnessFaceLift_orbit (hφ := hφ) s
  have heq : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (sosWitnessFaceOrientation ℓ) :=
    hs.trans horbit.symm
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk (sosWitnessFaceOrientation ℓ).1.1 := congrArg (fun z => z.1.1) heq
  have hnormal : q.1.2 = (sosWitnessFaceOrientation ℓ).1.2 := congrArg (fun z => z.1.2) heq
  have hperiod : q.1.1 - (sosWitnessFaceOrientation ℓ).1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [interface_quotientPhysicalPeriods] at hmem
  have hface : faceTile n Θ₁ Θ₂ q = faceTile n Θ₁ Θ₂ (sosWitnessFaceOrientation ℓ) := by
    rw [faceTile_eq_iff hφ hq hℓref]
    exact ⟨_, hperiod, by abel, hnormal⟩
  rw [hface]
  rfl

/-- The tiles of the carried footprint of a lower component are the tile codes of its planar
footprint. -/
theorem sosStackCoverComponentPeriodicTiles_eq (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (↑(sosStackCoverComponentPeriodicTiles h C) : Set (PeriodicTile n Θ₁ Θ₂)) =
      faceTile n Θ₁ Θ₂ '' historyFootprint h C := by
  ext t
  simp only [sosStackCoverComponentPeriodicTiles, sosStackCoverComponentFaceTiles,
    Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨q, hq, hqs⟩, rfl⟩
    exact ⟨q, hq, (tileMap_eq_faceTile s (historyFootprint_subset h C hq) hqs).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqref := historyFootprint_subset h C hq
    refine ⟨⟨_, q, hqref, rfl⟩, ⟨q, hq, rfl⟩, ?_⟩
    exact tileMap_eq_faceTile _ hqref rfl

/-- The finite set of pieces of the lower cover of a component. -/
def lowerPieces (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : Finset StackCoverPiece :=
  Finset.univ.image (sosStackCoverComponentPeriodicPieces h C)

theorem lowerPieces_tiles (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (⋃ p ∈ lowerPieces h C, (projectedPieceTiles n Θ₁ Θ₂ p : Set _)) =
      faceTile n Θ₁ Θ₂ '' historyFootprint h C := by
  rw [← sosStackCoverComponentPeriodicTiles_eq]
  have hc := (sosStackCover h C).covers
  ext t
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, lowerPieces, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨i, rfl⟩, ht⟩
    have : t ∈ sosStackCoverComponentPeriodicTiles h C := by
      rw [hc]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩
    exact this
  · intro ht
    have ht' : t ∈ sosStackCoverComponentPeriodicTiles h C := ht
    rw [hc] at ht'
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ht'
    exact ⟨_, ⟨i, rfl⟩, hi⟩

theorem lowerPieces_card_le (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    ((lowerPieces h C).card : ℝ) ≤ 75 * historyComponentExcess h C := by
  have h1 : (lowerPieces h C).card ≤ Fintype.card (SosStackCoverActualPieceIndex h C) := by
    unfold lowerPieces
    exact le_trans Finset.card_image_le (by simp)
  have h2 := (sosStackCover h C).count
  rw [sosComponentTotalExcess_eq_historyComponentExcess] at h2
  calc ((lowerPieces h C).card : ℝ) ≤ (Fintype.card (SosStackCoverActualPieceIndex h C) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2

/-- Multiplicity at most fifty within one component. -/
theorem lowerPieces_mult_le (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) (t : PeriodicTile n Θ₁ Θ₂) :
    ((lowerPieces h C).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤
      if t ∈ faceTile n Θ₁ Θ₂ '' historyFootprint h C then 50 else 0 := by
  split_ifs with ht
  · have ht' : t ∈ sosStackCoverComponentPeriodicTiles h C := by
      have : t ∈ (↑(sosStackCoverComponentPeriodicTiles h C) : Set _) := by
        rw [sosStackCoverComponentPeriodicTiles_eq]; exact ht
      exact this
    have hm := (sosStackCover h C).multiplicity t ht'
    unfold lowerPieces
    rw [Finset.filter_image]
    refine le_trans Finset.card_image_le ?_
    convert hm
  · have : ((lowerPieces h C).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hpt
      apply ht
      rw [← lowerPieces_tiles]
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hpt⟩
    rw [this]; simp

theorem lowerPieces_rows (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) {p : StackCoverPiece}
    (hp : p ∈ lowerPieces h C) {J : StraightRow} (hJ : p = .inr J) :
    (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(sosStackCover h C).rowsInReference i J hJ,
    (sosStackCover h C).rowsProjectInjectively i J hJ⟩

/-- Tile codes of distinct lower components are disjoint. -/
theorem lower_tiles_disjoint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    {C D : (historyOverlapGraph h).ConnectedComponent} (hne : C ≠ D) :
    Disjoint (faceTile n Θ₁ Θ₂ '' historyFootprint h C)
      (faceTile n Θ₁ Θ₂ '' historyFootprint h D) := by
  rw [← sosStackCoverComponentPeriodicTiles_eq, ← sosStackCoverComponentPeriodicTiles_eq]
  exact Finset.disjoint_coe.mpr (sosComponentPeriodicTiles_disjoint h C D hne)

end
end TiltedIsing.Impl.Interface
end
