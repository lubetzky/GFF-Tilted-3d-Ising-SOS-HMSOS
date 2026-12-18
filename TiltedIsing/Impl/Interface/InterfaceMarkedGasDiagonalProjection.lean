-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalRestriction
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Diagonal projection of actual interface changes -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Ising
open scoped Classical
noncomputable section

private theorem diagonal_projectedFace (K : ℤ) (b : Bond) :
    projectedPlaquetteTriangles (interfaceTranslateBond (sosMixedLiftTranslation K) b) =
      projectedPlaquetteTriangles b := by
  apply projectedPlaquetteTriangles_vertical
  simp [diagProj, sosMixedLiftTranslation]

private theorem diagonal_projectedCube (K : ℤ) (c : Cube) :
    cubeProjectionTriangles (c + sosMixedLiftTranslation K) = cubeProjectionTriangles c := by
  unfold cubeProjectionTriangles
  apply Finset.biUnion_congr rfl
  intro f hf
  have hb : cubeBoundaryBond (c + sosMixedLiftTranslation K) f =
      interfaceTranslateBond (sosMixedLiftTranslation K) (cubeBoundaryBond c f) := by
    rcases f with ⟨i, b⟩
    cases b <;> simp [cubeBoundaryBond, interfaceTranslateBond] <;> abel
  rw [hb, diagonal_projectedFace]

/-- The triangle projection of a disagreement set is invariant under a common diagonal shift. -/
theorem interfaceMarkedGas_diagonal_projectedDisagreement (K : ℤ) (a b : Cube → Bool) :
    projectCubeSet {c | sosMixedLiftTranslateConfiguration K a c ≠
      sosMixedLiftTranslateConfiguration K b c} = projectCubeSet {c | a c ≠ b c} := by
  ext v
  constructor
  · rintro ⟨c, hc, hv⟩
    refine ⟨c - sosMixedLiftTranslation K, ?_, ?_⟩
    · simpa only [sosMixedLiftTranslateConfiguration_apply, Set.mem_setOf_eq] using hc
    · have h := diagonal_projectedCube K (c - sosMixedLiftTranslation K)
      rw [sub_add_cancel] at h
      rwa [h] at hv
  · rintro ⟨c, hc, hv⟩
    refine ⟨c + sosMixedLiftTranslation K, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, sosMixedLiftTranslateConfiguration_apply, add_sub_cancel_right] using hc
    · rwa [diagonal_projectedCube]

/-- The projected change sets of all three actual isolated stages are unchanged
by diagonal translation. -/
theorem interfaceMarkedGas_actualDiagonal_projectedChanges
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    let b := interfaceMarkedGas_actualDiagonalAtom M a K
    let φ := (interfaceReferenceSurface M).1
    let φ' := (sosMixedLiftTranslateReference K (interfaceReferenceSurface M)).1
    projectCubeSet {c | interfaceRestrictedIntermediate b.history.lower b.history.verticalDefects
      (fun D => D = b.component) c ≠ φ' c} =
      projectCubeSet {c | interfaceRestrictedIntermediate a.history.lower a.history.verticalDefects
        (fun D => D = a.component) c ≠ φ c} ∧
    projectCubeSet {c | interfaceRestrictedOutput b.history.lower b.history.verticalDefects
      (fun D => D = b.component) c ≠ φ' c} =
      projectCubeSet {c | interfaceRestrictedOutput a.history.lower a.history.verticalDefects
        (fun D => D = a.component) c ≠ φ c} ∧
    projectCubeSet {c | interfaceRestrictedInterface b.history (fun D => D = b.component) c ≠ φ' c} =
      projectCubeSet {c | interfaceRestrictedInterface a.history (fun D => D = a.component) c ≠ φ c} := by
  dsimp only
  obtain ⟨hH, hS, hI⟩ := interfaceMarkedGas_actualDiagonal_restrictedConfigurations M a K
  rw [hH, hS, hI, sosMixedLiftTranslateReference_val]
  exact ⟨interfaceMarkedGas_diagonal_projectedDisagreement K _ _,
    interfaceMarkedGas_diagonal_projectedDisagreement K _ _,
    interfaceMarkedGas_diagonal_projectedDisagreement K _ _⟩

private theorem diagonal_face_projection (K : ℤ) (q : OrientedReferenceFace) :
    projectedPlaquetteTriangles (sosMixedTranslateOrientedFace K q).1 =
      projectedPlaquetteTriangles q.1 := by
  change projectedPlaquetteTriangles (interfaceTranslateBond (sosMixedLiftTranslation K) q.1) = _
  exact diagonal_projectedFace K q.1

private theorem diagonal_projectedFootprint (K : ℤ) (P : Set OrientedReferenceFace) :
    projectedFootprintTriangleSupport (sosMixedTranslateOrientedFace K '' P) =
      projectedFootprintTriangleSupport P := by
  have hm (q : OrientedReferenceFace) (v : HexVertex) :
      v ∈ projectedPlaquetteTriangles q.1 ↔
        v = (plaquetteEdge q.1.1 q.1.2).1 ∨ v = (plaquetteEdge q.1.1 q.1.2).2 := by
    simp [projectedPlaquetteTriangles]
  ext v
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
    exact ⟨q, hq, (hm q v).mp (by rw [← diagonal_face_projection K q]; exact (hm _ v).mpr hv)⟩
  · rintro ⟨q, hq, hv⟩
    refine ⟨sosMixedTranslateOrientedFace K q, ⟨q, hq, rfl⟩, ?_⟩
    apply (hm _ v).mp
    rw [diagonal_face_projection]
    exact (hm q v).mpr hv

private theorem diagonal_tilingClosure (K : ℤ) (φ : Cube → Bool) (S : Set HexVertex) :
    interfaceReferenceTilingClosure (sosMixedLiftTranslateConfiguration K φ) S =
      sosMixedTranslateOrientedFace K '' interfaceReferenceTilingClosure φ S := by
  ext q'
  obtain ⟨q, rfl⟩ := (sosMixedTranslateOrientedFaceEquiv K).surjective q'
  have href : sosMixedTranslateOrientedFace K q ∈
      orientedReferenceFaces (sosMixedLiftTranslateConfiguration K φ) ↔ q ∈ orientedReferenceFaces φ := by
    rw [← sosMixedLiftTranslate_orientedReferenceFaces]
    exact (sosMixedTranslateOrientedFaceEquiv K).injective.mem_set_image
  constructor
  · rintro ⟨hq, v, hv, hs⟩
    exact ⟨q, ⟨href.mp hq, v, by rwa [← diagonal_face_projection K q], hs⟩, rfl⟩
  · rintro ⟨p, ⟨hp, v, hv, hs⟩, he⟩
    have : p = q := (sosMixedTranslateOrientedFaceEquiv K).injective he
    subst p
    refine ⟨href.mpr hp, v, ?_, hs⟩
    change v ∈ projectedPlaquetteTriangles (sosMixedTranslateOrientedFace K q).1
    rwa [diagonal_face_projection]

/-- The expanded footprint of an actual atom moves with its diagonal translate. -/
theorem interfaceMarkedGas_actualDiagonal_expandedFootprint
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    interfaceExpandedFootprint (interfaceMarkedGas_actualDiagonalAtom M a K).history
        (interfaceMarkedGas_actualDiagonalAtom M a K).component =
      sosMixedTranslateOrientedFace K '' interfaceExpandedFootprint a.history a.component := by
  rw [interfaceMarkedGas_actualDiagonal_expandedFootprint_data, interfaceExpandedFootprint_eq_fromData]
  obtain ⟨hH, hS, hI⟩ := interfaceMarkedGas_restrictedConfigurations a
  rw [hH, hS, hI, sosMixedLiftTranslateReference_val]
  unfold interfaceExpandedFootprintFromData
  rw [diagonal_projectedFootprint, interfaceMarkedGas_diagonal_projectedDisagreement,
    interfaceMarkedGas_diagonal_projectedDisagreement, interfaceMarkedGas_diagonal_projectedDisagreement,
    diagonal_tilingClosure]
  rfl

private theorem familyTiles_eq_expandedFaceTiles
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) :
    (familyTiles B : Set (PeriodicTile n Θ₁ Θ₂)) =
      ⋃ a ∈ B, faceTile n Θ₁ Θ₂ '' interfaceExpandedFootprint a.history a.component := by
  ext t
  simp only [familyTiles, familyTileFaces, Finset.mem_coe, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, rfl⟩
    change s.1 ∈ familyPattern B at hs
    obtain ⟨a, ha, hpat⟩ := Finset.mem_biUnion.mp hs
    change s.1 ∈ interfacePerturbedExpandedPattern a at hpat
    rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset] at hpat
    obtain ⟨q, hq, hqs⟩ := hpat
    refine ⟨a, ha, q, hq, ?_⟩
    exact (tileMap_eq_faceTile s (interfaceExpandedFootprint_subset_reference _ _ hq) hqs).symm
  · rintro ⟨a, ha, q, hq, rfl⟩
    have hqref := interfaceExpandedFootprint_subset_reference a.history a.component hq
    let s : SosStackCoverTile n Θ₁ Θ₂ φ := ⟨_, q, hqref, rfl⟩
    refine ⟨s, ?_, tileMap_eq_faceTile s hqref rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, ?_⟩
    rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
    exact ⟨q, hq, rfl⟩

/-- The actual translated family has the same expanded periodic tile set. -/
theorem interfaceMarkedGas_actualDiagonalFamily_tiles
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) :
    familyTiles (interfaceMarkedGas_actualDiagonalFamily M B K) = familyTiles B := by
  apply Finset.coe_injective
  rw [familyTiles_eq_expandedFaceTiles, familyTiles_eq_expandedFaceTiles]
  ext t
  simp only [Set.mem_iUnion, exists_prop, interfaceMarkedGas_actualDiagonalFamily, Finset.mem_image]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, q', hq', rfl⟩
    rw [interfaceMarkedGas_actualDiagonal_expandedFootprint] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    refine ⟨a, ha, q, hq, ?_⟩
    simp [faceTile, sosMixedTranslateOrientedFace, sosMixedLiftTranslation,
      plaquetteEdge, diagProj, Prod.add_def]
  · rintro ⟨a, ha, q, hq, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, sosMixedTranslateOrientedFace K q, ?_, ?_⟩
    · rw [interfaceMarkedGas_actualDiagonal_expandedFootprint]
      exact ⟨q, hq, rfl⟩
    · simp [faceTile, sosMixedTranslateOrientedFace, sosMixedLiftTranslation,
        plaquetteEdge, diagProj, Prod.add_def]

/-- Diagonal transport preserves the cardinality of the actual expanded family pattern. -/
theorem interfaceMarkedGas_actualDiagonalFamily_pattern_card
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) :
    (familyPattern (interfaceMarkedGas_actualDiagonalFamily M B K)).card =
      (familyPattern B).card := by
  rw [← familyTiles_card, interfaceMarkedGas_actualDiagonalFamily_tiles, familyTiles_card]

/-- The diagonal transport preserves the enlargement built from each family's own tiles. -/
theorem interfaceMarkedGas_actualDiagonalFamily_enlargement_ownTiles
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (L R : ℝ) (hL : 1 < L) :
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      (familyTiles B) (fun i : ↥(familyPieces B) => i.1) L R =
    periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1)
      (familyTiles (interfaceMarkedGas_actualDiagonalFamily M B (-K)))
      (fun i : ↥(familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K))) => i.1) L R := by
  rw [interfaceMarkedGas_actualDiagonalFamily_tiles]
  exact interfaceMarkedGas_actualDiagonalFamily_enlargement M B K L R hL (familyTiles B)

/-- An actual witness is the enlargement of the translated family's own tiles and pieces. -/
theorem interfaceMarkedGas_actualDiagonalFamily_eq_witness_ownTiles
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β : ℝ)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (hL : 1 < historyLength β)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B W) :
    (W : Set (PeriodicTile n Θ₁ Θ₂)) =
      periodicStackEnlargement n Θ₁ Θ₂
        (surfacePlaquetteImage (sosMixedLiftTranslateReference (-K) (interfaceReferenceSurface M)).1)
        (familyTiles (interfaceMarkedGas_actualDiagonalFamily M B (-K)))
        (fun i : ↥(familyPieces (interfaceMarkedGas_actualDiagonalFamily M B (-K))) => i.1)
        (historyLength β) (historyRadius β) := by
  rw [interfaceMarkedGas_actualDiagonalFamily_tiles]
  exact interfaceMarkedGas_actualDiagonalFamily_eq_witness U M β B K hL W hW

end
end TiltedIsing.Impl.Interface
