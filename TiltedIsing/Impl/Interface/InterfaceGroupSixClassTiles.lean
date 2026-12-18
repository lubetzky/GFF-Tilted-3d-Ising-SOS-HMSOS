-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement
public import TiltedIsing.Impl.Interface.InterfaceMarkedExceptionalMassBound
public import TiltedIsing.Impl.Interface.InterfaceReferenceFaceGeometry

/-! # Tiles of a set of reference faces

§4 [`sec:model-grassmann`].  Dictionary between a set `P` of faces of the reference interface
(a pattern in the sense of `InterfaceFaceOf`) and the set `faceSetTiles φ hφ P` of its quotient tiles
(`PeriodicTile`), used to compare the pattern of an enlarged group with the lozenge patterns of the six-class
family.  For the pattern `familyPattern B` of an expanded component this is `familyTiles B`
(`faceSetTiles_familyPattern`); for the enlargement of a low-cost component with witness `W` it is `W`
(`faceSetTiles_enlargement_of_witness`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

local instance groupTilesTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _
local instance groupTilesVertexEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

section Basic

variable {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- The quotient tiles of the reference faces of a set of faces. -/
def faceSetTiles (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  (Finset.univ.filter fun s : SosStackCoverTile n Θ₁ Θ₂ φ => s.1 ∈ P).image
    (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))

variable {φ hφ}

theorem mem_faceSetTiles {P : Finset (InterfaceFaceOf n Θ₁ Θ₂)} {t : PeriodicTile n Θ₁ Θ₂} :
    t ∈ faceSetTiles φ hφ P ↔ ∃ s : SosStackCoverTile n Θ₁ Θ₂ φ, s.1 ∈ P ∧
      sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s = t := by
  unfold faceSetTiles
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem faceSetTiles_union (P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    faceSetTiles φ hφ (P ∪ Q) = faceSetTiles φ hφ P ∪ faceSetTiles φ hφ Q := by
  ext t
  simp only [mem_faceSetTiles, Finset.mem_union]
  constructor
  · rintro ⟨s, hs | hs, rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, Or.inl hs, rfl⟩
    · exact ⟨s, Or.inr hs, rfl⟩

theorem faceSetTiles_biUnion {ι : Type*} (s : Finset ι) (P : ι → Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    faceSetTiles φ hφ (s.biUnion P) = s.biUnion fun i => faceSetTiles φ hφ (P i) := by
  ext t
  simp only [mem_faceSetTiles, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
    exact ⟨i, hi, x, hx, rfl⟩
  · rintro ⟨i, hi, x, hx, rfl⟩
    exact ⟨x, ⟨i, hi, hx⟩, rfl⟩

theorem faceSetTiles_mono {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)} (h : P ⊆ Q) :
    faceSetTiles φ hφ P ⊆ faceSetTiles φ hφ Q := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_faceSetTiles.mp ht
  exact mem_faceSetTiles.mpr ⟨s, h hs, rfl⟩

/-- The tiles of a set of reference faces are as many as the faces. -/
theorem faceSetTiles_card {P : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    (faceSetTiles φ hφ P).card = P.card := by
  unfold faceSetTiles
  rw [Finset.card_image_of_injective _ (sosStackCoverTileToPeriodicTile_injective (φ := φ) (hφ := hφ))]
  have : (Finset.univ.filter fun s : SosStackCoverTile n Θ₁ Θ₂ φ => s.1 ∈ P).image
      Subtype.val = P := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · intro hf
      exact ⟨⟨f, hP hf⟩, hf, rfl⟩
  have h2 := Finset.card_image_of_injective
    (Finset.univ.filter fun s : SosStackCoverTile n Θ₁ Θ₂ φ => s.1 ∈ P)
    (Subtype.val_injective (p := fun f => f ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1))
  rw [this] at h2
  exact h2.symm

theorem faceSetTiles_subset_tiling (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    (↑(faceSetTiles φ hφ P) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
  rw [← sosStackCoverTileToPeriodicTile_range (φ := φ) (hφ := hφ)]
  intro t ht
  obtain ⟨s, -, rfl⟩ := mem_faceSetTiles.mp (Finset.mem_coe.mp ht)
  exact ⟨s, rfl⟩

/-- A vertex of the tile edge of a reference face is a triangle of the face, and conversely. -/
theorem mem_tileEdge_iff_mem_triangles (s : SosStackCoverTile n Θ₁ Θ₂ φ)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ periodicTileEdge n Θ₁ Θ₂ (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s) ↔
      v ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1 := by
  obtain ⟨q, hq, hqs⟩ := s.2
  rw [tileMap_eq_faceTile (hφ := hφ) s hq hqs]
  have := faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v
  rw [hqs] at this
  exact this.symm

/-- A reference face carried by the pattern of a set `W` of reference tiles has its tile in `W`
(distinct reference faces have disjoint triangle pairs). -/
theorem tile_mem_of_carried (hφ' : IsMonotoneSurface φ.1) (s : SosStackCoverTile n Θ₁ Θ₂ φ)
    {W : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hW : (↑W : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hc : InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) s.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s ∈ W := by
  obtain ⟨e, he, hec⟩ := hc
  obtain ⟨t', ht', rfl⟩ : ∃ t' ∈ W, periodicTileEdge n Θ₁ Θ₂ t' = e := by
    unfold periodicTilePattern at he
    exact Finset.mem_image.mp he
  have ht'r := hW (Finset.mem_coe.mpr ht')
  rw [← sosStackCoverTileToPeriodicTile_range (φ := φ) (hφ := hφ)] at ht'r
  obtain ⟨s', rfl⟩ := ht'r
  have hv : (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s').1 ∈
      periodicTileEdge n Θ₁ Θ₂ (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s') := by
    simp [periodicTileEdge]
  have h1 := hec _ hv
  have h2 := (mem_tileEdge_iff_mem_triangles s' _).mp hv
  by_cases hne : s.1 = s'.1
  · have : s = s' := Subtype.ext hne
    subst this
    exact ht'
  · exact absurd (Finset.disjoint_left.mp
      (interfaceReferenceFaces_triangles_disjoint hφ' s.2 s'.2 hne) h1) (not_not.mpr h2)

/-- The triangle support of the tiles of a set of reference faces is its triangle footprint. -/
theorem periodicPatternSupport_faceSetTiles {P : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    periodicPatternSupport n Θ₁ Θ₂ (faceSetTiles φ hφ P) = interfaceFaceFootprint P := by
  apply Finset.coe_injective
  rw [interfaceFaceFootprint_coe]
  ext v
  rw [Finset.mem_coe, mem_periodicPatternSupport_iff, mem_interfaceQuotientPatternTriangles_iff]
  constructor
  · rintro ⟨t, ht, hvt⟩
    obtain ⟨s, hs, rfl⟩ := mem_faceSetTiles.mp ht
    refine ⟨s.1, Finset.mem_coe.mpr hs, ?_⟩
    obtain ⟨q, hq, hqs⟩ := s.2
    rw [tileMap_eq_faceTile (hφ := hφ) s hq hqs] at hvt
    have := (faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v).mpr hvt
    rw [hqs] at this
    exact this
  · rintro ⟨f, hf, hvf⟩
    let s : SosStackCoverTile n Θ₁ Θ₂ φ := ⟨f, hP hf⟩
    refine ⟨sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s,
      mem_faceSetTiles.mpr ⟨s, Finset.mem_coe.mp hf, rfl⟩, ?_⟩
    obtain ⟨q, hq, hqs⟩ := s.2
    rw [tileMap_eq_faceTile (hφ := hφ) s hq hqs]
    have hvf' : v ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q).1 := by
      rw [hqs]; exact hvf
    exact (faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v).mp hvf'

end Basic

section Reference

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The tiles of the pattern of an expanded component are `familyTiles`. -/
theorem faceSetTiles_familyPattern (B : Finset (InterfaceAtomOf M)) :
    faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
        (interfaceExpandedComponentPattern M B) = familyTiles B := rfl

/-- **Tiles of the enlargement of a low-cost component**: for a six-class witness `W` of `B`, the
tiles of the enlarged pattern are exactly the tiles of `W`. -/
theorem faceSetTiles_enlargement_of_witness (U : InterfacePerturbation C₀) (β : ℝ)
    (B : Finset (InterfaceAtomOf M)) {W : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hW : InterfaceWitnessAt U β M B W) :
    faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
        (interfaceWitnessEnlargement U β M B) = W := by
  have hex : ∃ W, InterfaceWitnessAt U β M B W := ⟨W, hW⟩
  obtain ⟨W', hW', hiff⟩ := interfaceWitnessEnlargement_of_witness U β M B hex
  have hWW : W' = W := interfaceWitnessAt_unique hW' hW
  subst hWW
  have hφ := sosPhysicalImageReference_monotone M
  have hcont := hW'.2.1.contains
  have hin := hW'.2.1.in_tiling
  ext t
  rw [mem_faceSetTiles]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (hiff s.1).mp hs with hQ | ⟨-, hc⟩
    · have : sosStackCoverTileToPeriodicTile (φ := interfaceReferenceSurface M) (hφ := hφ) s ∈
          familyTiles B :=
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩, rfl⟩
      exact hcont this
    · exact tile_mem_of_carried hφ s hin hc
  · intro ht
    have ht' := hin (Finset.mem_coe.mpr ht)
    rw [← sosStackCoverTileToPeriodicTile_range (φ := interfaceReferenceSurface M)
      (hφ := hφ)] at ht'
    obtain ⟨s, rfl⟩ := ht'
    have hsref : s.1 ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
        (interfaceReferenceSurface M) := by
      have : (s.1 : InterfaceFaceOf n Θ₁ Θ₂) ∈ ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
          (interfaceReferenceSurface M) : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
          Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
        rw [interfacePositiveBudgetReferencePatch_coe]; exact s.2
      exact Finset.mem_coe.mp this
    exact ⟨s, (hiff s.1).mpr (Or.inr ⟨hsref, carried_of_tile_mem (hφ := hφ) s ht⟩), rfl⟩

/-- Off low cost the enlargement is the expanded pattern, whose tiles are `familyTiles`. -/
theorem faceSetTiles_enlargement_of_not_lowCost (U : InterfacePerturbation C₀) (β : ℝ)
    (B : Finset (InterfaceAtomOf M)) (h : ¬ InterfaceExpandedComponentLowCost β M B) :
    faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
        (interfaceWitnessEnlargement U β M B) = familyTiles B := by
  rw [interfaceWitnessEnlargement_of_not_lowCost U β M B h]
  rfl

end Reference

end
end TiltedIsing.Impl.Interface
