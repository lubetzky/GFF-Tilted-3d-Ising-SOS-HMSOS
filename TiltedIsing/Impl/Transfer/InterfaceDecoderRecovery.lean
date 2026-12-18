-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderDef
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData
public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsChange
public import TiltedIsing.Impl.Interface.ExpandedFootprintCoverage
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement
public import TiltedIsing.Impl.Interface.InterfacePlanarLiftCubes

/-! # The recovery lemma: every changed cube is recorded at its own diagonal site

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and §3.3.6 [`sec:interface-perturbed-projected-history`] (the expanded
footprint of an isolated component covers the projections of the cubes it changes).  The joint-limit
record of a group at a site `x` lists the changed cubes lying over the planar component of the black
triangle over `x` (`planarRelativeCubes`).  This file proves, for every stage:

* the cube-projection triangles of a cube changed by an atom at stage 1 (`intermediate`), stage 2
  (`finalSurface`) or in the interface lie in the footprint of the atom, hence of the regrouped group
  (`interfaceAtom_changedCube_footprint_stage`, `interfaceGroup_changedCube_footprint_stage`);
* the six hexagon triangles of such a cube lie in the planar component of the black triangle over its
  own diagonal site `diagProj c`, i.e. the cube lies over that component
  (`cubeOver_planarComponent_of_footprint`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

section Atoms

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The restriction of an isolated atom history to its own component is its lower intermediate. -/
theorem interfaceRestrictedIntermediate_atom (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedIntermediate G.history.lower G.history.verticalDefects
        (fun D => D = G.component) = G.history.lower.intermediate := by
  let X := G.history
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = G.component
  have hmem : ∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d =
        G.component :=
    fun d => (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (G.everyMemberBelongs d)
  have hOut : interfaceRetainedOuterDefects X.lower X.verticalDefects keep =
      X.lower.outerDefects := by
    unfold interfaceRetainedOuterDefects
    apply Finset.filter_true_of_mem
    intro a ha
    exact ⟨ha, hmem _⟩
  unfold interfaceRestrictedIntermediate
  rw [X.lower.intermediateIsPatch]
  congr 1

/-- The restriction of an isolated atom history to its own component is its lower final surface. -/
theorem interfaceRestrictedOutput_atom (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedOutput G.history.lower G.history.verticalDefects
        (fun D => D = G.component) = G.history.lower.finalSurface := by
  let X := G.history
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = G.component
  have hmem : ∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d =
        G.component :=
    fun d => (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (G.everyMemberBelongs d)
  have hIn : interfaceRetainedInnerDefects X.lower X.verticalDefects keep =
      X.lower.innerDefects := by
    unfold interfaceRetainedInnerDefects
    apply Finset.filter_true_of_mem
    intro a ha
    exact ⟨ha, hmem _⟩
  have hInt := interfaceRestrictedIntermediate_atom G
  unfold interfaceRestrictedOutput
  rw [hInt]
  funext c
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl, X.lower.finalIsPatch]
  congr 1

/-- The footprint triangles of a cube changed by an atom at one of the three stages (the
intermediate or final surface or the interface differs from the reference `φ` at `c`). -/
theorem interfaceAtom_changedCube_projection_stage
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (c : Cube)
    (hc : G.history.lower.intermediate c ≠ φ.1 c ∨ G.history.lower.finalSurface c ≠ φ.1 c ∨
      G.history.interface c ≠ φ.1 c) :
    (cubeProjectionTriangles c : Set HexVertex) ⊆
      projectedFootprintTriangleSupport (interfaceExpandedFootprint G.history G.component) := by
  intro v hv
  have hcov := interfaceExpandedFootprint_covers_changes G.history G.component
  apply hcov
  rcases hc with h | h | h
  · refine Or.inl (Or.inl ⟨c, ?_, hv⟩)
    change interfaceRestrictedIntermediate G.history.lower G.history.verticalDefects
      (fun D => D = G.component) c ≠ φ.1 c
    rwa [interfaceRestrictedIntermediate_atom]
  · refine Or.inl (Or.inr ⟨c, ?_, hv⟩)
    change interfaceRestrictedOutput G.history.lower G.history.verticalDefects
      (fun D => D = G.component) c ≠ φ.1 c
    rwa [interfaceRestrictedOutput_atom]
  · refine Or.inr ⟨c, ?_, hv⟩
    change interfaceRestrictedInterface G.history (fun D => D = G.component) c ≠ φ.1 c
    rwa [interfaceRestrictedInterface_atom]

/-- The quotient triangles of the projection of a cube changed by an atom (at any stage) lie in the
footprint of the atom's expanded pattern. -/
theorem interfaceAtom_changedCube_footprint_stage
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (c : Cube)
    (hc : G.history.lower.intermediate c ≠ φ.1 c ∨ G.history.lower.finalSurface c ≠ φ.1 c ∨
      G.history.interface c ≠ φ.1 c) :
    ∀ u ∈ cubeProjectionTriangles c, quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      interfaceFaceFootprint (interfacePerturbedExpandedPattern G) := by
  intro u hu
  have hsub := interfaceAtom_changedCube_projection_stage G c hc (Finset.mem_coe.mpr hu)
  have hq : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈ interfaceQuotientPatternTriangles
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint G.history G.component) := by
    rw [interfaceQuotientPatternTriangles_image_eq]
    exact ⟨u, hsub, rfl⟩
  have hc' : ((interfacePerturbedExpandedPattern G :
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
        Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint G.history G.component := by
    rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  rw [← hc'] at hq
  have : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      (interfaceFaceFootprint (interfacePerturbedExpandedPattern G) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    rw [interfaceFaceFootprint_coe]
    exact hq
  exact this

/-- **Changed cubes lie in the group footprint (all stages)**: if an atom of a regrouped group
changes `c` at some stage, the projection triangles of `c` lie in the footprint of the group's
enlarged pattern. -/
theorem interfaceGroup_changedCube_footprint_stage
    {enl : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
    {g : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))}
    {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ} (hG : G ∈ g.biUnion id) (c : Cube)
    (hc : G.history.lower.intermediate c ≠ φ.1 c ∨ G.history.lower.finalSurface c ≠ φ.1 c ∨
      G.history.interface c ≠ φ.1 c) :
    ∀ u ∈ cubeProjectionTriangles c, quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      interfaceFaceFootprint (mixedFamilyPattern enl g) := by
  intro u hu
  obtain ⟨B, hBg, hGB⟩ := Finset.mem_biUnion.mp hG
  exact interfaceFaceFootprint_mono
    (interfaceAtomPattern_subset_group (hcover B) hBg hGB)
    (interfaceAtom_changedCube_footprint_stage G c hc u hu)

end Atoms

/-! ## The hexagon of a cube lies in the planar component of its own site -/

section Planar

variable {L : AddSubgroup HexCoord}

theorem hexTri_mem_cubeProjectionTriangles (c : Cube) (k : Fin 6) :
    hexTri c k ∈ cubeProjectionTriangles c :=
  projectedPlaquetteTriangles_subset_cubeProjection_left (c, hexLineDir k 0)
    (hexTri_line c k).1

/-- The black triangle over the diagonal site of a cube is the first triangle of its hexagon. -/
theorem hexTri_zero (c : Cube) : hexTri c 0 = blackVertex (diagProj c) := rfl

/-- If the six hexagon triangles of `c` lie in the preimage of `S`, then `c` lies over the planar
component of the black triangle over its own diagonal site. -/
theorem cubeOver_planarComponent_of_hexTri (S : Set (QuotientHexVertex L)) (c : Cube)
    (h : ∀ k : Fin 6, hexTri c k ∈ planarPreimage L S) :
    CubeOver (planarComponent L S (blackVertex (diagProj c))) c := by
  have h0 : blackVertex (diagProj c) ∈ planarPreimage L S := by
    have := h 0
    rwa [hexTri_zero] at this
  have key : ∀ m : ℕ, ∀ k : Fin 6, (k : ℕ) = m →
      hexTri c k ∈ planarComponent L S (blackVertex (diagProj c)) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have : k = 0 := Fin.ext (by simpa using hk)
      subst this
      exact ⟨h0, Relation.ReflTransGen.refl⟩
    | succ m ih =>
      intro k hk
      have hm : m < 5 := by have := k.isLt; omega
      let k' : Fin 6 := ⟨m, by omega⟩
      have hk' : k = k' + 1 := Fin.ext (by
        simp only [Fin.val_add, k']
        have : (1 : Fin 6).val = 1 := rfl
        rw [this]
        omega)
      have hprev := ih k' rfl
      rw [hk']
      refine ⟨h0, Relation.ReflTransGen.tail hprev.2 ⟨h k', h (k' + 1), hexTri_adj c k'⟩⟩
  intro k
  exact key k k rfl

/-- Footprint form: if the quotient of every triangle of the projection of `c` lies in `S`, then
`c` lies over the planar component of the black triangle over `diagProj c`. -/
theorem cubeOver_planarComponent_of_footprint (S : Set (QuotientHexVertex L)) (c : Cube)
    (h : ∀ u ∈ cubeProjectionTriangles c, quotientHex L u ∈ S) :
    CubeOver (planarComponent L S (blackVertex (diagProj c))) c :=
  cubeOver_planarComponent_of_hexTri S c fun k => h _ (hexTri_mem_cubeProjectionTriangles c k)

/-- The black triangle over the diagonal site of a cube lies in the preimage of `S` if the
projection of the cube is covered. -/
theorem blackVertex_diagProj_mem_planarPreimage (S : Set (QuotientHexVertex L)) (c : Cube)
    (h : ∀ u ∈ cubeProjectionTriangles c, quotientHex L u ∈ S) :
    blackVertex (diagProj c) ∈ planarPreimage L S :=
  h _ (hexTri_mem_cubeProjectionTriangles c 0)

end Planar

/-! ## Statement

Source: §3.3.6 [`sec:interface-perturbed-projected-history`] (expanded footprints cover changed cubes) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean:
`interfaceAtom_changedCube_footprint_stage`, `interfaceGroup_changedCube_footprint_stage`,
`cubeOver_planarComponent_of_footprint`.  Premise of the group version: the enlargement covers the
expanded patterns of its atoms (`interfaceWitnessEnlargement_cover`).  Conclusion: the projection
triangles of a cube changed by an atom at any of the three stages lie in the footprint of the group,
hence the cube lies over the planar component of its own diagonal site.  Constants: none. -/

end

end TiltedIsing.Impl.Transfer

end
