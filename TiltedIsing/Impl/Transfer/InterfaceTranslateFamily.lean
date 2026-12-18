-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateTiles

/-! # Translation of expanded families -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- The union of the expanded patterns of a family translates with its atoms. -/
theorem interfaceFamilyPattern_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0)) :
    familyPattern (B.map ⟨interfaceAtomTr (hφ0' := hφ0') u hφ,
      interfaceAtomTr_injective u hφ⟩) =
      (familyPattern B).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  ext q
  simp only [familyPattern, TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hq⟩
    change q ∈ interfacePerturbedExpandedPattern (interfaceAtomTr (hφ0' := hφ0') u hφ a) at hq
    rw [interfacePerturbedExpandedPattern_translate] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨p, ⟨a, ha, hp⟩, rfl⟩
  · rintro ⟨p, ⟨a, ha, hp⟩, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    change _ ∈ interfacePerturbedExpandedPattern (interfaceAtomTr (hφ0' := hφ0') u hφ a)
    rw [interfacePerturbedExpandedPattern_translate]
    exact Finset.mem_map.mpr ⟨p, hp, rfl⟩

/-- Family tiles are the face tiles of reference faces whose quotient belongs to the family pattern. -/
theorem interfaceFamilyTiles_mem_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))
    (t : PeriodicTile n Θ₁ Θ₂) :
    t ∈ familyTiles B ↔ ∃ q ∈ orientedReferenceFaces φ.1,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ familyPattern B ∧
      faceTile n Θ₁ Θ₂ q = t := by
  simp only [familyTiles, familyTileFaces, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hqs⟩ := s.2
    exact ⟨q, hq, hqs ▸ hs, (tileMap_eq_faceTile s hq hqs).symm⟩
  · rintro ⟨q, hq, hqB, rfl⟩
    refine ⟨⟨_, q, hq, rfl⟩, hqB, ?_⟩
    exact tileMap_eq_faceTile _ hq rfl

/-- The periodic tiles of an expanded family commute with translation. -/
theorem interfaceFamilyTiles_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0)) :
    familyTiles (B.map ⟨interfaceAtomTr (hφ0' := hφ0') u hφ,
      interfaceAtomTr_injective u hφ⟩) =
      (familyTiles B).map (periodicTileShift n Θ₁ Θ₂ (diagProj u)).toEmbedding := by
  have href (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈ orientedReferenceFaces φ'.1 ↔ q ∈ orientedReferenceFaces φ.1 := by
    rw [hφ, mem_orientedReferenceFaces_interfaceTranslate]
    have he : orientedFaceShift (-u) (orientedFaceShift u q) = q := by
      rcases q with ⟨⟨x, i⟩, b⟩
      simp [orientedFaceShift_neg_apply, orientedFaceShift]
    rw [he]
  ext t
  rw [interfaceFamilyTiles_mem_iff, Finset.mem_map]
  constructor
  · rintro ⟨q', hq', hqB, ht⟩
    obtain ⟨q, rfl⟩ := (orientedFaceShift u).surjective q'
    rw [interfaceFamilyPattern_translate, quotientOrientedFace_shift] at hqB
    obtain ⟨r, hr, he⟩ := Finset.mem_map.mp hqB
    have hqB' : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ familyPattern B := by
      have := (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).injective he
      simpa [this] using hr
    refine ⟨faceTile n Θ₁ Θ₂ q, ?_, ?_⟩
    · exact (interfaceFamilyTiles_mem_iff B _).mpr ⟨q, (href q).mp hq', hqB', rfl⟩
    · exact (faceTile_shift n Θ₁ Θ₂ u q).symm.trans ht
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hqB, rfl⟩ := (interfaceFamilyTiles_mem_iff B s).mp hs
    refine ⟨orientedFaceShift u q, (href q).mpr hq, ?_, faceTile_shift n Θ₁ Θ₂ u q⟩
    rw [interfaceFamilyPattern_translate, quotientOrientedFace_shift]
    exact Finset.mem_map.mpr ⟨_, hqB, rfl⟩

end
end TiltedIsing.Impl.Transfer
