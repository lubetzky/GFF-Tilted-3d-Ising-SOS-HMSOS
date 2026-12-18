-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceAtomCover
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionRegrouping
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprints
public import TiltedIsing.Impl.Sos.SosWitnessEnergy

/-! # The three-stage stack cover of an expanded component

§4 [`sec:model-grassmann`]: "... form groups from the expanded components of
`prop:interface-perturbed-expanded-footprints`. ... Writing `E=E(𝒢)`, the expanded footprints add at most `3E` singleton tiles
to the old cover, giving a cover by at most `CE` rows and dots with bounded multiplicity."  For a finite family `B` of atoms (base interface components) with pairwise disjoint
projected footprints, `familyPieces B` is the union of the covers `atomPieces a` of the base
footprints and of one singleton per added reference lozenge `Q_B ∖ ⋃ P_a`:

* `familyPieces_tiles`: exact cover of the tiles `familyTiles B` of the expanded pattern;
* `familyPieces_card_le`: at most `78 E` pieces, `E = Σ_a E_a`;
* `familyPieces_mult_le`: every tile lies in at most `76 = 75 + 1` pieces;
* `familyPieces_rows`: rows lie in the reference and project injectively.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

local instance familyCoverTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ

/-- Base components with pairwise disjoint projected footprints. -/
def InterfaceAtomsCompatible (B : Finset Atom) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
    Disjoint (interfaceBudgetComponentProjectedFootprint a)
      (interfaceBudgetComponentProjectedFootprint b)

/-- Sub-families of a compatible family are compatible. -/
theorem InterfaceAtomsCompatible.mono {S B : Finset Atom} (hS : InterfaceAtomsCompatible S)
    (hB : B ⊆ S) : InterfaceAtomsCompatible B :=
  fun a ha b hb hne => hS a (hB ha) b (hB hb) hne

/-- The base components of a complete history are compatible: the `InterfaceCompatibleComponentCollection`
decomposition of a complete history has pairwise disjoint projected footprints. Every expanded component
(an overlap component of the expanded patterns) of a compatible family is a compatible family. -/
theorem interfaceAtomsCompatible_of_mem_expandedComponents {S : Finset Atom}
    (hS : InterfaceAtomsCompatible S) {B : Finset Atom}
    (hB : B ∈ interfacePerturbedExpandedComponents S) : InterfaceAtomsCompatible B := by
  obtain ⟨C, rfl⟩ := (mem_mixedComponents interfacePerturbedExpandedPattern S B).mp hB
  exact hS.mono (mixedComponent_subset interfacePerturbedExpandedPattern S C)

/-- The footprint of a base component lies in the reference. -/
theorem interfaceProposedGroupFootprint_subset (a : Atom) :
    interfaceProposedGroupFootprint a ⊆ orientedReferenceFaces φ.1 :=
  interfaceBaseFootprintComponents_subset _ _ _

/-- The expanded pattern of an atom consists of reference faces. -/
theorem interfacePerturbedExpandedPattern_subset (a : Atom) :
    (↑(interfacePerturbedExpandedPattern a) : Set (QuotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  exact Set.image_mono (interfaceExpandedFootprint_subset_reference a.history a.component)

/-- The pattern of an expanded component. -/
def familyPattern (B : Finset Atom) : Finset (QuotientOrientedFace
    (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  mixedFamilyPattern interfacePerturbedExpandedPattern B

theorem familyPattern_subset (B : Finset Atom) :
    (↑(familyPattern B) : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  intro f hf
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hf
  exact interfacePerturbedExpandedPattern_subset a ha

/-- The reference faces of the expanded pattern, as stack-cover tiles. -/
def familyTileFaces (B : Finset Atom) : Finset (SosStackCoverTile n Θ₁ Θ₂ φ) :=
  Finset.univ.filter fun s => s.1 ∈ familyPattern B

/-- The quotient tiles of the expanded pattern. -/
def familyTiles (B : Finset Atom) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  (familyTileFaces B).image (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))

/-- The added reference faces: those of the expanded pattern outside every base footprint. -/
def extraFaces (B : Finset Atom) : Finset (SosStackCoverTile n Θ₁ Θ₂ φ) :=
  (familyTileFaces B).filter fun s => ∀ a ∈ B, s.1 ∉ interfaceBudgetComponentProjectedFootprint a

/-- The singleton pieces, one for each added reference lozenge. -/
def extraPieces (B : Finset Atom) : Finset StackCoverPiece :=
  (extraFaces B).image fun s =>
    .inl (surfacePlaquetteEdge φ.1 (sosWitnessFaceLift (hφ := hφ) s))

/-- The row and dot cover of an expanded component. -/
def familyPieces (B : Finset Atom) : Finset StackCoverPiece :=
  B.biUnion atomPieces ∪ extraPieces B

theorem familyTiles_card (B : Finset Atom) : (familyTiles B).card = (familyPattern B).card := by
  unfold familyTiles
  rw [Finset.card_image_of_injective _ (sosStackCoverTileToPeriodicTile_injective (φ := φ) (hφ := hφ))]
  unfold familyTileFaces
  have : (Finset.univ.filter fun s : SosStackCoverTile n Θ₁ Θ₂ φ => s.1 ∈ familyPattern B).image
      Subtype.val = familyPattern B := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · intro hf
      exact ⟨⟨f, familyPattern_subset B hf⟩, hf, rfl⟩
  have h2 := Finset.card_image_of_injective
    (Finset.univ.filter fun s : SosStackCoverTile n Θ₁ Θ₂ φ => s.1 ∈ familyPattern B)
    (Subtype.val_injective (p := fun f => f ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1))
  rw [this] at h2
  exact h2.symm

/-- A face of the reference lies in the tile set of a planar reference footprint iff its orbit
meets the footprint. -/
theorem tileMap_mem_tiles_iff (s : SosStackCoverTile n Θ₁ Θ₂ φ) (F : Set OrientedReferenceFace)
    (hF : F ⊆ orientedReferenceFaces φ.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s ∈ faceTile n Θ₁ Θ₂ '' F ↔
      s.1 ∈ quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F := by
  constructor
  · rintro ⟨q, hq, hqt⟩
    obtain ⟨r, hr, hrs⟩ := s.2
    have h1 := tileMap_eq_faceTile (hφ := hφ) s hr hrs
    have hqr : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r := by
      apply orbit_eq_of_faceTile_eq hφ (hF hq) hr
      rw [hqt, h1]
    exact ⟨q, hq, hqr.trans hrs⟩
  · rintro ⟨q, hq, hqs⟩
    exact ⟨q, hq, (tileMap_eq_faceTile (hφ := hφ) s (hF hq) hqs).symm⟩

theorem familyPieces_tiles (B : Finset Atom) :
    (⋃ p ∈ familyPieces B, (projectedPieceTiles n Θ₁ Θ₂ p : Set _)) =
      (↑(familyTiles B) : Set (PeriodicTile n Θ₁ Θ₂)) := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, familyPieces, Finset.mem_union,
    Finset.mem_biUnion, familyTiles, familyTileFaces, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, (⟨a, haB, hpa⟩ | hpe), ht⟩
    · -- a tile of a base footprint
      have hmem : t ∈ ⋃ p ∈ atomPieces a, (projectedPieceTiles n Θ₁ Θ₂ p : Set _) :=
        Set.mem_iUnion₂.mpr ⟨p, Finset.mem_coe.mpr hpa, ht⟩
      rw [atomPieces_tiles] at hmem
      obtain ⟨q, hq, rfl⟩ := hmem
      have hqref := interfaceProposedGroupFootprint_subset a hq
      refine ⟨⟨_, q, hqref, rfl⟩, ?_, tileMap_eq_faceTile _ hqref rfl⟩
      refine Finset.mem_biUnion.mpr ⟨a, haB, ?_⟩
      have := interfacePerturbedExpandedPattern_contains_old a
        (⟨q, hq, rfl⟩ : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
          interfaceBudgetComponentProjectedFootprint a)
      exact this
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hpe
      simp only [projectedPieceTiles, Finset.mem_singleton] at ht
      have hs1 : s ∈ familyTileFaces B := (Finset.mem_filter.mp hs).1
      exact ⟨s, (Finset.mem_filter.mp hs1).2, ht.symm⟩
  · rintro ⟨s, hs, rfl⟩
    by_cases hs' : ∀ a ∈ B, s.1 ∉ interfaceBudgetComponentProjectedFootprint a
    · refine ⟨.inl (surfacePlaquetteEdge φ.1 (sosWitnessFaceLift (hφ := hφ) s)),
        Or.inr (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨?_, hs'⟩, rfl⟩), ?_⟩
      · simpa [familyTileFaces] using hs
      · simp [projectedPieceTiles, sosStackCoverTileToPeriodicTile]
    · push Not at hs'
      obtain ⟨a, haB, haf⟩ := hs'
      have hmem : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s ∈
          faceTile n Θ₁ Θ₂ '' interfaceProposedGroupFootprint a :=
        (tileMap_mem_tiles_iff s _ (interfaceProposedGroupFootprint_subset a)).mpr haf
      rw [← atomPieces_tiles] at hmem
      obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨p, Or.inl ⟨a, haB, Finset.mem_coe.mp hp⟩, ht⟩

/-- The tiles of the expanded pattern lie in the projected reference tiling. -/
theorem familyTiles_subset_tiling (B : Finset Atom) :
    (↑(familyTiles B) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
  intro t ht
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht
  rw [← sosStackCoverTileToPeriodicTile_range (φ := φ) (hφ := hφ)]
  exact ⟨s, rfl⟩

/-- The added reference faces of an atom are at most `3 E`. -/
theorem expandedPattern_sdiff_card_le (a : Atom) :
    (((interfacePerturbedExpandedPattern a).filter fun f =>
      f ∉ interfaceBudgetComponentProjectedFootprint a).card : ℝ) ≤
      3 * interfaceProposedGroupEnergy a := by
  have hb := interfacePerturbedExpandedFootprint_projection_size_bound a.history a.component
  have hset : (↑((interfacePerturbedExpandedPattern a).filter fun f =>
      f ∉ interfaceBudgetComponentProjectedFootprint a) :
        Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) =
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint a.history a.component) \
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        (interfaceBaseFootprintComponents a.history.lower a.history.verticalDefects
          a.component).1) := by
    ext f
    simp [interfacePerturbedExpandedPattern, interfaceBudgetComponentProjectedFootprint,
      interfaceProposedGroupFootprint, Finset.coe_filter]
  rw [← Set.ncard_coe_finset, hset]
  exact hb

theorem extraFaces_card_le (B : Finset Atom) :
    ((extraFaces B).card : ℝ) ≤ 3 * ∑ a ∈ B, interfaceProposedGroupEnergy a := by
  have hsub : (extraFaces B).image Subtype.val ⊆ B.biUnion fun a =>
      (interfacePerturbedExpandedPattern a).filter fun f =>
        f ∉ interfaceBudgetComponentProjectedFootprint a := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    have hs1' : s.1 ∈ familyPattern B := (Finset.mem_filter.mp hs1).2
    obtain ⟨a, haB, haQ⟩ := Finset.mem_biUnion.mp hs1'
    exact Finset.mem_biUnion.mpr ⟨a, haB, Finset.mem_filter.mpr ⟨haQ, hs2 a haB⟩⟩
  have h1 : (extraFaces B).card ≤ ∑ a ∈ B,
      ((interfacePerturbedExpandedPattern a).filter fun f =>
        f ∉ interfaceBudgetComponentProjectedFootprint a).card := by
    calc (extraFaces B).card = ((extraFaces B).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : (∑ a ∈ B, (((interfacePerturbedExpandedPattern a).filter fun f =>
        f ∉ interfaceBudgetComponentProjectedFootprint a).card : ℝ)) ≤
      3 * ∑ a ∈ B, interfaceProposedGroupEnergy a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => expandedPattern_sdiff_card_le a
  calc ((extraFaces B).card : ℝ) ≤ ∑ a ∈ B, (((interfacePerturbedExpandedPattern a).filter fun f =>
        f ∉ interfaceBudgetComponentProjectedFootprint a).card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

/-- At most `78 E` pieces cover the expanded pattern. -/
theorem familyPieces_card_le (B : Finset Atom) :
    ((familyPieces B).card : ℝ) ≤ 78 * ∑ a ∈ B, interfaceProposedGroupEnergy a := by
  have h1 : (B.biUnion atomPieces).card ≤ ∑ a ∈ B, (atomPieces a).card := Finset.card_biUnion_le
  have h2 : (extraPieces B).card ≤ (extraFaces B).card := Finset.card_image_le
  have h3 : (familyPieces B).card ≤ (B.biUnion atomPieces).card + (extraPieces B).card :=
    Finset.card_union_le _ _
  have h4 : (∑ a ∈ B, ((atomPieces a).card : ℝ)) ≤ 75 * ∑ a ∈ B, interfaceProposedGroupEnergy a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => atomPieces_card_le_energy a
  have h5 := extraFaces_card_le B
  have h6 : ((familyPieces B).card : ℝ) ≤ (∑ a ∈ B, ((atomPieces a).card : ℝ)) +
      ((extraFaces B).card : ℝ) := by
    have := h3.trans (Nat.add_le_add h1 h2)
    exact_mod_cast this
  linarith

/-- Every tile lies in at most `76 = 75 + 1` pieces of the cover of an expanded component. -/
theorem familyPieces_mult_le (B : Finset Atom) (hB : InterfaceAtomsCompatible B)
    (t : PeriodicTile n Θ₁ Θ₂) :
    ((familyPieces B).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤ 76 := by
  unfold familyPieces
  rw [Finset.filter_union]
  refine le_trans (Finset.card_union_le _ _) ?_
  have hex : ((extraPieces B).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp p' hp'
    obtain ⟨hp, hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp', hpt'⟩ := Finset.mem_filter.mp hp'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hp'
    simp only [projectedPieceTiles, Finset.mem_singleton] at hpt hpt'
    have : s = s' := sosStackCoverTileToPeriodicTile_injective (φ := φ) (hφ := hφ)
      (by
        change projectPeriodicTile n Θ₁ Θ₂ _ = projectPeriodicTile n Θ₁ Θ₂ _
        exact hpt.symm.trans hpt')
    rw [this]
  have hat : ((B.biUnion atomPieces).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤
      75 := by
    rw [Finset.filter_biUnion]
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ a ∈ B, ((atomPieces a).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤
        if t ∈ faceTile n Θ₁ Θ₂ '' interfaceProposedGroupFootprint a then 75 else 0 := by
      intro a _
      split_ifs with ht
      · exact atomPieces_mult_le a t
      · have : ((atomPieces a).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro p hp hpt
          apply ht
          rw [← atomPieces_tiles]
          exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_coe.mpr hp, hpt⟩
        rw [this]; simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    set Bs := B.filter fun a => t ∈ faceTile n Θ₁ Θ₂ '' interfaceProposedGroupFootprint a with hBs
    have hsum : (∑ a ∈ B, (if t ∈ faceTile n Θ₁ Θ₂ '' interfaceProposedGroupFootprint a
        then 75 else 0)) = 75 * Bs.card := by
      rw [hBs, Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    have hle : Bs.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hne
      obtain ⟨haB, ha'⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbB, hb'⟩ := Finset.mem_filter.mp hb
      obtain ⟨q, hq, hqt⟩ := ha'
      obtain ⟨r, hr, hrt⟩ := hb'
      have hqr := orbit_eq_of_faceTile_eq hφ (interfaceProposedGroupFootprint_subset a hq)
        (interfaceProposedGroupFootprint_subset b hr) (hqt.trans hrt.symm)
      exact Set.disjoint_left.mp (hB a haB b hbB hne) ⟨q, hq, rfl⟩ ⟨r, hr, hqr.symm⟩
    rw [hsum]; omega
  omega

/-- The rows of the cover of an expanded component lie in the reference and project
injectively. -/
theorem familyPieces_rows (B : Finset Atom) {p : StackCoverPiece} (hp : p ∈ familyPieces B)
    {J : StraightRow} (hJ : p = .inr J) :
    (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨a, -, hpa⟩ := Finset.mem_biUnion.mp hp
    exact atomPieces_rows a hpa hJ
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hp
    cases hJ

/-- A base component has excess at least two. -/
theorem interfaceProposedGroupEnergy_ge_two (a : Atom) : 2 ≤ interfaceProposedGroupEnergy a := by
  rw [interfaceProposedGroupEnergy_eq]
  have hlow : ∀ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
      2 ≤ historyComponentExcess a.history.lower C := fun C => by
    have := sosComponentTotalExcess_ge_two a.history.lower C
    rwa [sosComponentTotalExcess_eq_historyComponentExcess] at this
  have hvert : ∀ d ∈ a.history.verticalDefects, (2 : ℝ) ≤ (axisTorusDefectExcess d : ℝ) := by
    intro d hd
    have h1 := interfacePerturbedMixedEnvelopes_verticalDefectSupportEnergy d
    have h2 : 1 ≤ d.support.ncard := by
      obtain ⟨x, hx⟩ := a.history.verticalNonempty d hd
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
    have : 2 ≤ axisTorusDefectExcess d := by omega
    exact_mod_cast this
  have hL0 : (0 : ℝ) ≤ ∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
      historyComponentExcess a.history.lower C :=
    Finset.sum_nonneg fun C _ => by linarith [hlow C]
  have hV0 : (0 : ℝ) ≤ ∑ d ∈ a.history.verticalDefects, (axisTorusDefectExcess d : ℝ) :=
    Finset.sum_nonneg fun d _ => Nat.cast_nonneg _
  obtain ⟨x, -⟩ := a.component.nonempty_supp
  cases x with
  | inl C =>
    have : historyComponentExcess a.history.lower C ≤
        ∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
          historyComponentExcess a.history.lower C :=
      Finset.single_le_sum (f := fun C => historyComponentExcess a.history.lower C)
        (fun C _ => by linarith [hlow C]) (Finset.mem_univ C)
    linarith [hlow C]
  | inr d =>
    have : (axisTorusDefectExcess d.1 : ℝ) ≤
        ∑ d ∈ a.history.verticalDefects, (axisTorusDefectExcess d : ℝ) :=
      Finset.single_le_sum (f := fun d => (axisTorusDefectExcess d : ℝ))
        (fun d _ => Nat.cast_nonneg _) d.2
    linarith [hvert d.1 d.2]

end
end TiltedIsing.Impl.Interface
end

/-!
## Statement — `atomPieces_*`, `familyPieces_*` (`prop:interface-mixed-envelopes`)

Source: §3.3.4 [`sec:interface-coefficients`] (proposition and proof) and §4 [`sec:model-grassmann`] ("Writing `E=E(𝒢)`, the expanded footprints add at most `3E` singleton tiles to the old cover, giving a cover by at most `CE` rows
and dots with bounded multiplicity"). The row/dot cover of the base component is `atomPieces a`
(`InterfaceAtomCover`: lower covers `lowerPieces`, multiplicity `50`, plus third-stage covers
`thirdStagePieces`, multiplicity `25`); that of the expanded component is `familyPieces B`.

* `atomPieces_tiles a`: `⋃ p ∈ atomPieces a, projectedPieceTiles p = faceTile '' interfaceProposedGroupFootprint a`.
* `atomPieces_card_le_energy a`: `|atomPieces a| ≤ 75 E(a)`, `E = interfaceProposedGroupEnergy`
  (`75 E₁₂ + 38 E₃`, using `75 |D_δ| ≤ 38 E₃(δ)`, the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]).
* `atomPieces_mult_le a t`: every tile lies in at most `75 = 50 + 25` pieces (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]).
* `atomPieces_rows`: rows lie in the reference tiling `surfacePlaquetteImage φ.1` and project injectively
  to the quotient, including for noncontractible footprints (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]: no nonzero vertical period).
* `familyPieces_tiles B`: exact cover of `familyTiles B` (the quotient tiles of the expanded pattern
  `Q_B`), by `B.biUnion atomPieces` and one singleton per added reference lozenge (`extraPieces`).
* `familyPieces_card_le B`: `|familyPieces B| ≤ 78 Σ_a E(a)` (`75 E + 3 E`, using
  `expandedPattern_sdiff_card_le`: `|Q_a \ P_a| ≤ 3 E_a`, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
* `familyPieces_mult_le B hB t`: every tile lies in at most `76 = 75 + 1` pieces.
* `familyTiles_card`: `|familyTiles B| = |Q_B|`; `familyTiles_subset_tiling`: the tiles lie in the
  projected reference tiling.

Quantifier order: for every period `n Θ₁ Θ₂`, every monotone periodic reference `φ`, every base
component (resp. finite family `B`). All constants (75, 38, 3, 78, 76) are absolute. Premises:
`atomPieces_*` none; `familyPieces_mult_le` takes `InterfaceAtomsCompatible B` (pairwise disjoint projected
footprints, true for the base components of one complete history because overlapping base
footprints are merged; not derived here), the other `familyPieces_*` none. NOT covered: connectedness
of the pattern (a hypothesis of the periodic witness, supplied by the connectedness of expanded
footprints); the application of the periodic witness is `InterfaceWitnessExistence`.
-/
