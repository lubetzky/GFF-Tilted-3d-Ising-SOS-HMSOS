-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateQuotient
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport
public import TiltedIsing.Impl.Interface.ExpandedFootprint

/-! # Translation of cube projections -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The projected boundary triangles of a cube translate with the cube. -/
theorem cubeProjectionTriangles_translate (c u : Cube) :
    (cubeProjectionTriangles (c + u) : Set HexVertex) =
      interfaceTranslateHexSet (diagProj u) (cubeProjectionTriangles c) := by
  ext v
  simp only [cubeProjectionTriangles, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
    true_and, interfaceTranslateHexSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hv⟩
    have hb : cubeBoundaryBond (c + u) f = interfaceTranslateBond u (cubeBoundaryBond c f) := by
      rcases f with ⟨i, b⟩
      cases b <;> simp [cubeBoundaryBond, interfaceTranslateBond] <;> abel
    rw [hb] at hv
    change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond u (cubeBoundaryBond c f)) : Set HexVertex) at hv
    rw [projectedPlaquetteTriangles_translateBond] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, ⟨f, hw⟩, rfl⟩
  · rintro ⟨w, ⟨f, hw⟩, rfl⟩
    refine ⟨f, ?_⟩
    have hb : cubeBoundaryBond (c + u) f = interfaceTranslateBond u (cubeBoundaryBond c f) := by
      rcases f with ⟨i, b⟩
      cases b <;> simp [cubeBoundaryBond, interfaceTranslateBond] <;> abel
    rw [hb]
    change translateHex (diagProj u) w ∈
      (projectedPlaquetteTriangles (interfaceTranslateBond u (cubeBoundaryBond c f)) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨w, hw, rfl⟩

/-- Projecting a translated cube set translates its triangle support. -/
theorem projectCubeSet_translate (C : Set Cube) (u : Cube) :
    projectCubeSet ((fun c => c + u) '' C) = interfaceTranslateHexSet (diagProj u) (projectCubeSet C) := by
  ext v
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hv⟩
    change v ∈ (cubeProjectionTriangles (c + u) : Set HexVertex) at hv
    rw [cubeProjectionTriangles_translate] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, ⟨c, hc, hw⟩, rfl⟩
  · rintro ⟨w, ⟨c, hc, hw⟩, rfl⟩
    refine ⟨c + u, ⟨c, hc, rfl⟩, ?_⟩
    change translateHex (diagProj u) w ∈ (cubeProjectionTriangles (c + u) : Set HexVertex)
    rw [cubeProjectionTriangles_translate]
    exact ⟨w, hw, rfl⟩

/-- Projecting translated oriented faces translates their triangle support. -/
theorem projectedFootprintTriangleSupport_translate (P : Set OrientedReferenceFace) (u : Cube) :
    projectedFootprintTriangleSupport (orientedFaceShift u '' P) =
      interfaceTranslateHexSet (diagProj u) (projectedFootprintTriangleSupport P) := by
  have hm (q : OrientedReferenceFace) (v : HexVertex) :
      v ∈ (projectedPlaquetteTriangles q.1 : Set HexVertex) ↔
        v = (plaquetteEdge q.1.1 q.1.2).1 ∨ v = (plaquetteEdge q.1.1 q.1.2).2 := by
    simp [projectedPlaquetteTriangles]
  ext v
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
    have hv' := (hm (orientedFaceShift u q) v).mpr hv
    change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond u q.1) : Set HexVertex) at hv'
    rw [projectedPlaquetteTriangles_translateBond] at hv'
    obtain ⟨w, hw, rfl⟩ := hv'
    exact ⟨w, ⟨q, hq, (hm q w).mp hw⟩, rfl⟩
  · rintro ⟨w, ⟨q, hq, hw⟩, rfl⟩
    refine ⟨orientedFaceShift u q, ⟨q, hq, rfl⟩, ?_⟩
    apply (hm (orientedFaceShift u q) _).mp
    change translateHex (diagProj u) w ∈
      (projectedPlaquetteTriangles (interfaceTranslateBond u q.1) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨w, (hm q w).mpr hw, rfl⟩

/-- Tiling closure commutes with simultaneous translation of reference and triangles. -/
theorem interfaceReferenceTilingClosure_translate (φ : Cube → Bool) (S : Set HexVertex) (u : Cube) :
    interfaceReferenceTilingClosure (physicalInterfaceCubeTranslate u φ)
      (interfaceTranslateHexSet (diagProj u) S) =
        orientedFaceShift u '' interfaceReferenceTilingClosure φ S := by
  ext q'
  obtain ⟨q, rfl⟩ := (orientedFaceShift u).surjective q'
  have href : orientedFaceShift u q ∈ orientedReferenceFaces (physicalInterfaceCubeTranslate u φ) ↔
      q ∈ orientedReferenceFaces φ := by
    rw [mem_orientedReferenceFaces_interfaceTranslate]
    have h : orientedFaceShift (-u) (orientedFaceShift u q) = q := by
      rcases q with ⟨⟨c, i⟩, b⟩
      simp [orientedFaceShift_neg_apply, orientedFaceShift]
    rw [h]
  have htri (v : HexVertex) :
      v ∈ (projectedPlaquetteTriangles (orientedFaceShift u q).1 : Set HexVertex) ↔
        ∃ w ∈ projectedPlaquetteTriangles q.1, v = translateHex (diagProj u) w := by
    change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond u q.1) : Set HexVertex) ↔ _
    rw [projectedPlaquetteTriangles_translateBond]
    rfl
  constructor
  · rintro ⟨hq, v, hv, w, hw, hEq⟩
    obtain ⟨z, hz, hEq'⟩ := (htri v).mp hv
    have : z = w := translateHex_injective (diagProj u) (hEq'.symm.trans hEq)
    subst z
    exact ⟨q, ⟨href.mp hq, w, hz, hw⟩, rfl⟩
  · rintro ⟨p, ⟨hp, w, hw, hS⟩, heq⟩
    have : p = q := (orientedFaceShift u).injective heq
    subst p
    exact ⟨href.mpr hp, translateHex (diagProj u) w, (htri _).mpr ⟨w, hw, rfl⟩,
      w, hS, rfl⟩

end
end TiltedIsing.Impl.Interface
