-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicHistoryReanchor
public import TiltedIsing.Impl.Interface.InterfaceFamilyCover
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedRegrouped
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprints

/-! # The expanded pattern of an actual reanchored atom

The cube and plaquette projections are unchanged by the diagonal
displacement, so the reference tiling closure just moves with its faces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

local notation "shiftFace" => sosMixedTranslateOrientedFace
local notation "shiftSpin" => sosMixedLiftTranslateConfiguration

/-- Reanchoring transports the whole base footprint of an isolated atom. -/
theorem interfaceProposedGroupFootprint_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    interfaceProposedGroupFootprint (z.diagonalTranslate K) =
      shiftFace K '' interfaceProposedGroupFootprint z := by
  let g := z.history.diagonalTranslateGraph K
  have h (d : InterfaceBaseObject z.history.lower z.history.verticalDefects) :=
    z.history.diagonalTranslate_assignedFootprint K d
  ext q
  simp only [interfaceProposedGroupFootprint, interfaceBaseFootprintComponents, Set.mem_iUnion,
    Set.mem_image]
  constructor
  · rintro ⟨d, _, hd⟩
    obtain ⟨c, rfl⟩ := g.surjective d
    change q ∈ interfaceBaseAssignedFootprint (z.history.diagonalTranslate K).lower
      (z.history.diagonalTranslate K).verticalDefects (z.history.diagonalTranslateBase K c) at hd
    rw [h c] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact ⟨p, ⟨c, z.everyMemberBelongs c, hp⟩, rfl⟩
  · rintro ⟨p, ⟨d, _, hd⟩, rfl⟩
    refine ⟨g d, (z.diagonalTranslate K).everyMemberBelongs (g d), ?_⟩
    change shiftFace K p ∈ interfaceBaseAssignedFootprint (z.history.diagonalTranslate K).lower
      (z.history.diagonalTranslate K).verticalDefects (z.history.diagonalTranslateBase K d)
    rw [h d]
    exact ⟨p, hd, rfl⟩

private theorem reanchorTrianglesBond (K : ℤ) (g : Bond) :
    projectedPlaquetteTriangles (interfaceTranslateBond (sosMixedLiftTranslation K) g) =
      projectedPlaquetteTriangles g := by
  have he := sosMixedLiftTranslate_plaquetteEdge K g.1 g.2
  unfold projectedPlaquetteTriangles
  change { (plaquetteEdge (g.1 + sosMixedLiftTranslation K) g.2).1,
    (plaquetteEdge (g.1 + sosMixedLiftTranslation K) g.2).2 } = _
  rw [he]

private theorem reanchorTrianglesCube (K : ℤ) (c : Cube) :
    cubeProjectionTriangles (c + sosMixedLiftTranslation K) = cubeProjectionTriangles c := by
  unfold cubeProjectionTriangles
  apply Finset.biUnion_congr rfl
  intro i _
  have h : cubeBoundaryBond (c + sosMixedLiftTranslation K) i =
      interfaceTranslateBond (sosMixedLiftTranslation K) (cubeBoundaryBond c i) := by
    cases hi : i.2 <;> simp only [cubeBoundaryBond, interfaceTranslateBond, hi, Bool.false_eq_true,
      ite_false, ite_true]
    congr 1
    abel
  rw [h, reanchorTrianglesBond]

private theorem reanchorProjectChanges (K : ℤ) (σ τ : Cube → Bool) :
    projectCubeSet {c | shiftSpin K σ c ≠ shiftSpin K τ c} = projectCubeSet {c | σ c ≠ τ c} := by
  let d := sosMixedLiftTranslation K
  ext v
  constructor
  · rintro ⟨c, hc, hv⟩
    have hv' := reanchorTrianglesCube K (c - d)
    rw [sub_add_cancel] at hv'
    exact ⟨c - d, hc, hv' ▸ hv⟩
  · rintro ⟨c, hc, hv⟩
    refine ⟨c + d, ?_, (reanchorTrianglesCube K c).symm ▸ hv⟩
    change σ (c + d - d) ≠ τ (c + d - d)
    rwa [add_sub_cancel_right]

private theorem reanchorFootprintTriangles (K : ℤ) (P : Set OrientedReferenceFace) :
    projectedFootprintTriangleSupport (shiftFace K '' P) = projectedFootprintTriangleSupport P := by
  ext v
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
    have he := sosMixedLiftTranslate_plaquetteEdge K q.1.1 q.1.2
    change v = (plaquetteEdge (q.1.1 + sosMixedLiftTranslation K) q.1.2).1 ∨
      v = (plaquetteEdge (q.1.1 + sosMixedLiftTranslation K) q.1.2).2 at hv
    rw [he] at hv
    exact ⟨q, hq, hv⟩
  · rintro ⟨q, hq, hv⟩
    refine ⟨shiftFace K q, ⟨q, hq, rfl⟩, ?_⟩
    change v = (plaquetteEdge (q.1.1 + sosMixedLiftTranslation K) q.1.2).1 ∨
      v = (plaquetteEdge (q.1.1 + sosMixedLiftTranslation K) q.1.2).2
    rwa [sosMixedLiftTranslate_plaquetteEdge]

private theorem reanchorReferenceClosure (K : ℤ) (φ : Cube → Bool) (A : Set HexVertex) :
    interfaceReferenceTilingClosure (shiftSpin K φ) A =
      shiftFace K '' interfaceReferenceTilingClosure φ A := by
  ext p
  constructor
  · rintro ⟨hp, v, hv, hvA⟩
    rw [← sosMixedLiftTranslate_orientedReferenceFaces] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    change v ∈ projectedPlaquetteTriangles
      (interfaceTranslateBond (sosMixedLiftTranslation K) q.1) at hv
    rw [reanchorTrianglesBond] at hv
    exact ⟨q, ⟨hq, v, hv, hvA⟩, rfl⟩
  · rintro ⟨q, ⟨hq, v, hv, hvA⟩, rfl⟩
    refine ⟨?_, v, ?_, hvA⟩
    · rw [← sosMixedLiftTranslate_orientedReferenceFaces]
      exact ⟨q, hq, rfl⟩
    · change v ∈ projectedPlaquetteTriangles (interfaceTranslateBond (sosMixedLiftTranslation K) q.1)
      rwa [reanchorTrianglesBond]

/-- Every face of an actual expanded atom pattern translates with the
common diagonal displacement, before taking the physical quotient. -/
theorem interfaceExpandedFootprint_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    let z' := z.diagonalTranslate K
    interfaceExpandedFootprint z'.history z'.component =
      shiftFace K '' interfaceExpandedFootprint z.history z.component := by
  intro z'
  have hexp {ψ : PeriodicTorusSurface n a b} {hψ : IsMonotoneSurface ψ.1}
      (u : @InterfaceProposedGroupHistory n a b ψ hψ) :
      interfaceExpandedFootprint u.history u.component =
        interfaceExpandedFootprintFromData ψ.1 (interfaceProposedGroupFootprint u)
          u.history.lower.intermediate u.history.lower.finalSurface u.history.interface := by
    rw [interfaceExpandedFootprint_eq_fromData, interfaceProposedGroup_keep_eq_all u,
      interfaceRestrictedIntermediate_all u.history, interfaceRestrictedOutput_all u.history,
      interfaceRestrictedInterface_all u.history]
    rfl
  rw [hexp z', hexp z]
  change interfaceExpandedFootprintFromData (shiftSpin K φ.1)
    (interfaceProposedGroupFootprint (z.diagonalTranslate K))
    (shiftSpin K z.history.lower.intermediate) (shiftSpin K z.history.lower.finalSurface)
    (shiftSpin K z.history.interface) = _
  unfold interfaceExpandedFootprintFromData
  rw [interfaceProposedGroupFootprint_diagonalTranslate, reanchorFootprintTriangles,
    reanchorProjectChanges, reanchorProjectChanges, reanchorProjectChanges, reanchorReferenceClosure]

private theorem reanchorFamilyTiles_mem
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (t : PeriodicTile n a b) :
    t ∈ familyTiles B ↔ ∃ z ∈ B, ∃ f ∈ interfaceExpandedFootprint z.history z.component,
      faceTile n a b f = t := by
  have hm (s : SosStackCoverTile n a b φ) :
      s ∈ familyTileFaces B ↔ ∃ z ∈ B, s.1 ∈ interfacePerturbedExpandedPattern z := by
    change s ∈ Finset.univ.filter (fun s => s.1 ∈ familyPattern B) ↔ _
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact Finset.mem_biUnion
  simp only [familyTiles, Finset.mem_image, hm]
  constructor
  · rintro ⟨s, ⟨z, hz, hs⟩, rfl⟩
    rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset] at hs
    obtain ⟨f, hf, hfs⟩ := hs
    exact ⟨z, hz, f, hf, (tileMap_eq_faceTile (hφ := hφ) s
      (interfaceExpandedFootprint_subset_reference z.history z.component hf) hfs).symm⟩
  · rintro ⟨z, hz, f, hf, rfl⟩
    have hfref := interfaceExpandedFootprint_subset_reference z.history z.component hf
    let s : SosStackCoverTile n a b φ := ⟨_, f, hfref, rfl⟩
    refine ⟨s, ⟨z, hz, ?_⟩, tileMap_eq_faceTile (hφ := hφ) s hfref rfl⟩
    rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
    exact ⟨f, hf, rfl⟩

/-- The expanded family has the same tile set on the diagonal torus
after reanchoring all its actual atoms. -/
theorem familyTiles_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) :
    familyTiles (B.image (fun z => z.diagonalTranslate K)) = familyTiles B := by
  have hface (q : OrientedReferenceFace) : faceTile n a b (shiftFace K q) = faceTile n a b q := by
    unfold faceTile
    exact congrArg (projectPeriodicTile n a b) (sosMixedLiftTranslate_plaquetteEdge K q.1.1 q.1.2)
  ext t
  rw [reanchorFamilyTiles_mem, reanchorFamilyTiles_mem]
  constructor
  · rintro ⟨u, hu, q, hq, ht⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    rw [interfaceExpandedFootprint_diagonalTranslate] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨z, hz, p, hp, (hface p).symm.trans ht⟩
  · rintro ⟨z, hz, q, hq, ht⟩
    refine ⟨z.diagonalTranslate K, Finset.mem_image.mpr ⟨z, hz, rfl⟩, shiftFace K q, ?_,
      (hface q).trans ht⟩
    rw [interfaceExpandedFootprint_diagonalTranslate]
    exact ⟨q, hq, rfl⟩

end
end TiltedIsing.Impl.Interface
