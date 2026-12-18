-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateFamily

/-! # Singleton pieces of expanded families -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A singleton extra piece is determined, after projection, by a reference face in the
expanded family pattern outside every original footprint. -/
theorem interfaceExtraPieces_projected_iff
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (t : PeriodicTile n a b) :
    (∃ p ∈ extraPieces B, projectedPieceTiles n a b p = {t}) ↔
      ∃ q ∈ orientedReferenceFaces φ.1,
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈ familyPattern B ∧
        (∀ x ∈ B, quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∉
          interfaceBudgetComponentProjectedFootprint x) ∧ faceTile n a b q = t := by
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hsp, hso⟩ := Finset.mem_filter.mp hs
    have hsp' := (Finset.mem_filter.mp hsp).2
    obtain ⟨q, hq, hqs⟩ := s.2
    refine ⟨q, hq, hqs ▸ hsp', ?_, ?_⟩
    · intro x hx
      simpa only [hqs] using hso x hx
    · have htile := tileMap_eq_faceTile (hφ := hφ) s hq hqs
      have hsingle : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s = t := by
        simpa [projectedPieceTiles, sosStackCoverTileToPeriodicTile] using ht
      exact htile.symm.trans hsingle
  · rintro ⟨q, hq, hp, ho, rfl⟩
    let s : SosStackCoverTile n a b φ := ⟨_, q, hq, rfl⟩
    refine ⟨_, Finset.mem_image.mpr ⟨s, ?_, rfl⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ho⟩
    · have he := tileMap_eq_faceTile (hφ := hφ) s hq rfl
      simpa [projectedPieceTiles, sosStackCoverTileToPeriodicTile] using congrArg (fun x => ({x} : Finset _)) he

/-- The quotient footprint of an atom is transported by the face translation. -/
theorem interfaceProjectedFootprint_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ) :
    interfaceBudgetComponentProjectedFootprint (interfaceAtomTr (hφ0' := hφ') u h G) =
      (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n a b) u) ''
        interfaceBudgetComponentProjectedFootprint G := by
  unfold interfaceBudgetComponentProjectedFootprint
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨_, ⟨orientedFaceShift (-u) q, ?_, rfl⟩, ?_⟩
    · exact (interfaceProposedGroupFootprint_translate u h G q).mp hq
    · rw [← quotientOrientedFace_shift]
      congr 1
      rcases q with ⟨⟨c, i⟩, z⟩
      simp [orientedFaceShift]
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨orientedFaceShift u q, ?_, quotientOrientedFace_shift _ u q⟩
    apply (interfaceProposedGroupFootprint_translate u h G _).mpr
    simpa [orientedFaceShift] using hq

/-- The projected singleton tiles of a family's extra pieces commute with translation. -/
theorem interfaceExtraPieces_projected_translate
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (t : PeriodicTile n a b) :
    (∃ p ∈ extraPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩),
        projectedPieceTiles n a b p = {periodicTileShift n a b (diagProj u) t}) ↔
      ∃ p ∈ extraPieces B, projectedPieceTiles n a b p = {t} := by
  rw [interfaceExtraPieces_projected_iff, interfaceExtraPieces_projected_iff]
  have href (q : OrientedReferenceFace) :
      orientedFaceShift u q ∈ orientedReferenceFaces φ'.1 ↔ q ∈ orientedReferenceFaces φ.1 := by
    rw [h, mem_orientedReferenceFaces_interfaceTranslate]
    have he : orientedFaceShift (-u) (orientedFaceShift u q) = q := by
      rcases q with ⟨⟨x, i⟩, c⟩
      simp [orientedFaceShift]
    rw [he]
  have hpattern (q : OrientedReferenceFace) :
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) (orientedFaceShift u q) ∈
          familyPattern (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
            interfaceAtomTr_injective u h⟩) ↔
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈ familyPattern B := by
    rw [interfaceFamilyPattern_translate, quotientOrientedFace_shift]
    simp
  have hold (q : OrientedReferenceFace) (G : @InterfaceProposedGroupHistory n a b φ hφ) :
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) (orientedFaceShift u q) ∈
        interfaceBudgetComponentProjectedFootprint (interfaceAtomTr (hφ0' := hφ') u h G) ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈
        interfaceBudgetComponentProjectedFootprint G := by
    rw [interfaceProjectedFootprint_translate, quotientOrientedFace_shift]
    constructor
    · rintro ⟨y, hy, he⟩
      have := (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n a b) u).injective he
      simpa [this] using hy
    · intro hy
      exact ⟨_, hy, rfl⟩
  constructor
  · rintro ⟨q', hq', hp, ho, ht⟩
    obtain ⟨q, rfl⟩ := (orientedFaceShift u).surjective q'
    refine ⟨q, (href q).mp hq', (hpattern q).mp hp, ?_, ?_⟩
    · intro G hG hmem
      apply ho _ (Finset.mem_map.mpr ⟨G, hG, rfl⟩)
      exact (hold q G).mpr hmem
    · apply (periodicTileShift n a b (diagProj u)).injective
      rw [← faceTile_shift]
      exact ht
  · rintro ⟨q, hq, hp, ho, ht⟩
    refine ⟨orientedFaceShift u q, (href q).mpr hq, (hpattern q).mpr hp, ?_, ?_⟩
    · intro G hG hmem
      obtain ⟨G₀, hG₀, he⟩ := Finset.mem_map.mp hG
      subst G
      exact ho G₀ hG₀ ((hold q G₀).mp hmem)
    · rw [faceTile_shift, ht]

/-- Each extra piece has exactly one projected tile. -/
theorem interfaceExtraPiece_singleton
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    {p : StackCoverPiece} (hp : p ∈ extraPieces B) :
    ∃ t, projectedPieceTiles n a b p = {t} := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨_, rfl⟩

/-- Every extra piece has a translated projected counterpart. -/
theorem interfaceExtraPieces_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    {p : StackCoverPiece} (hp : p ∈ extraPieces B) :
    ∃ q ∈ extraPieces (B.map ⟨interfaceAtomTr (hφ0' := hφ') u h,
        interfaceAtomTr_injective u h⟩),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨t, ht⟩ := interfaceExtraPiece_singleton B hp
  obtain ⟨q, hq, hqt⟩ := (interfaceExtraPieces_projected_translate u h B t).mpr ⟨p, hp, ht⟩
  exact ⟨q, hq, by simpa [ht] using hqt⟩

/-- Every translated extra piece has an original projected counterpart. -/
theorem interfaceExtraPieces_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    {q : StackCoverPiece} (hq : q ∈ extraPieces (B.map
      ⟨interfaceAtomTr (hφ0' := hφ') u h, interfaceAtomTr_injective u h⟩)) :
    ∃ p ∈ extraPieces B,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) := by
  obtain ⟨t', ht'⟩ := interfaceExtraPiece_singleton _ hq
  obtain ⟨t, rfl⟩ := (periodicTileShift n a b (diagProj u)).surjective t'
  obtain ⟨p, hp, hpt⟩ := (interfaceExtraPieces_projected_translate u h B t).mp ⟨q, hq, ht'⟩
  exact ⟨p, hp, by simpa [hpt] using ht'⟩

end
end TiltedIsing.Impl.Transfer
