-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGas
public import TiltedIsing.Impl.Interface.InterfacePlanarReanchorGraph
public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Diagonal reanchoring of actual lift-first planar blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem diagonalShift_edge (k : ℤ) (c : Cube) (j : Fin 3) :
    plaquetteEdge (c + (k, k, k)) j = plaquetteEdge c j := by
  rw [plaquetteEdge_translate]
  simp [diagProj, translateHex, ← Prod.zero_eq_mk]

/-- The diagonal lift action fixes the projected triangle set of any oriented mask. -/
theorem auxiliaryLiftFirst_planarTriangleSupport_diagonalShift (k : ℤ) (F : Set OrientedReferenceFace) :
    projectedFootprintTriangleSupport (sosLocalityFaceShift (k, k, k) ⁻¹' F) =
      projectedFootprintTriangleSupport F := by
  ext v
  constructor
  · rintro ⟨q, hq, hv⟩
    refine ⟨sosLocalityFaceShift (k, k, k) q, hq, ?_⟩
    change v = (plaquetteEdge (q.1.1 + (k, k, k)) q.1.2).1 ∨
      v = (plaquetteEdge (q.1.1 + (k, k, k)) q.1.2).2
    rwa [diagonalShift_edge]
  · rintro ⟨q, hq, hv⟩
    obtain ⟨r, rfl⟩ := (sosLocalityFaceShift (k, k, k)).surjective q
    refine ⟨r, hq, ?_⟩
    change v = (plaquetteEdge (r.1.1 + (k, k, k)) r.1.2).1 ∨
      v = (plaquetteEdge (r.1.1 + (k, k, k)) r.1.2).2 at hv
    rwa [diagonalShift_edge] at hv

private theorem shift_componentFootprint {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (v : Cube) (C : H.overlapGraph.ConnectedComponent) :
    (H.shift v).componentFootprint ((H.shift_graphIso v).connectedComponentEquiv C) =
      sosLocalityFaceShift v ⁻¹' H.componentFootprint C := by
  let g := H.shift_graphIso v
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨a, rfl⟩ := g.surjective d
    have hA : a ∈ C.supp := by
      have he : H.overlapGraph.connectedComponentMk (g.symm (g a)) = C :=
        SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
      rw [g.symm_apply_apply] at he
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mpr he
    change q ∈ (H.shift v).assignedFootprint (H.shift_baseEquiv v a) at hq
    rw [H.shift_assignedFootprint] at hq
    exact Set.mem_iUnion₂.mpr ⟨a, hA, hq⟩
  · intro hq
    obtain ⟨a, ha, hq⟩ := Set.mem_iUnion₂.mp hq
    refine Set.mem_iUnion₂.mpr ⟨g a,
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr ha, ?_⟩
    change q ∈ (H.shift v).assignedFootprint (H.shift_baseEquiv v a)
    rw [H.shift_assignedFootprint]
    exact hq

private theorem shift_baseChange {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (v : Cube) (C : H.overlapGraph.ConnectedComponent) :
    {c | auxiliaryLiftFirstPlanarBaseChange (H.shift v)
        ((H.shift_graphIso v).connectedComponentEquiv C) c} =
      (fun c => c + v) ⁻¹' {c | auxiliaryLiftFirstPlanarBaseChange H C c} := by
  let g := H.shift_graphIso v
  let E : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstPlanarOwner (H.shift v) :=
    Equiv.sumCongr (planarHistory_shift_defectEquiv v H.lower) (H.shift_verticalEquiv v)
  have comp (d : AuxiliaryLiftFirstPlanarOwner H) :
      auxiliaryLiftFirstPlanarOwnerBaseComponent (H.shift v) (E d) =
        g.connectedComponentEquiv (auxiliaryLiftFirstPlanarOwnerBaseComponent H d) := by
    cases d <;> rfl
  have moved (d : AuxiliaryLiftFirstPlanarOwner H) (c : Cube) :
      auxiliaryLiftFirstPlanarOwnerChange (H.shift v) (E d) c ↔
        auxiliaryLiftFirstPlanarOwnerChange H d (c + v) := by
    rcases d with (a | a) | a <;> rfl
  ext c
  constructor
  · rintro ⟨d, hD, hc⟩
    obtain ⟨a, rfl⟩ := E.surjective d
    exact ⟨a, g.connectedComponentEquiv.injective ((comp a).symm.trans hD), (moved a c).mp hc⟩
  · rintro ⟨a, rfl, hc⟩
    exact ⟨E a, comp a, (moved a c).mpr hc⟩

private theorem shift_projectedTriangles (v : Cube) (q : OrientedReferenceFace) (x : HexVertex) :
    x ∈ projectedPlaquetteTriangles q.1 ↔
      translateHex (diagProj v) x ∈ projectedPlaquetteTriangles (sosLocalityFaceShift v q).1 := by
  rw [mem_projectedPlaquetteTriangles_iff, mem_projectedPlaquetteTriangles_iff]
  change (_ ∨ _) ↔
    (translateHex (diagProj v) x = (plaquetteEdge (q.1.1 + v) q.1.2).1 ∨
      translateHex (diagProj v) x = (plaquetteEdge (q.1.1 + v) q.1.2).2)
  rw [plaquetteEdge_translate]
  exact or_congr (translateHex_injective _).eq_iff.symm (translateHex_injective _).eq_iff.symm

/-- Projecting the shifted face mask pulls its triangle support back by
the same diagonal translation. -/
theorem auxiliaryLiftFirst_projectedFootprint_preimage (v : Cube) (F : Set OrientedReferenceFace) :
    projectedFootprintTriangleSupport (sosLocalityFaceShift v ⁻¹' F) =
      translateHex (diagProj v) ⁻¹' projectedFootprintTriangleSupport F := by
  ext x
  constructor
  · rintro ⟨q, hq, hx⟩
    exact ⟨sosLocalityFaceShift v q, hq, (mem_projectedPlaquetteTriangles_iff _ _).mp
      ((shift_projectedTriangles v q x).mp ((mem_projectedPlaquetteTriangles_iff _ _).mpr hx))⟩
  · rintro ⟨q, hq, hx⟩
    obtain ⟨p, rfl⟩ := (sosLocalityFaceShift v).surjective q
    exact ⟨p, hq, (mem_projectedPlaquetteTriangles_iff _ _).mp
      ((shift_projectedTriangles v p x).mpr ((mem_projectedPlaquetteTriangles_iff _ _).mpr hx))⟩

private theorem shift_cubeTriangle (v c : Cube) (x : HexVertex) :
    x ∈ cubeProjectionTriangles c ↔
      translateHex (diagProj v) x ∈ cubeProjectionTriangles (c + v) := by
  simp only [cubeProjectionTriangles, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine exists_congr fun f => ?_
  have hf : cubeBoundaryBond (c + v) f = (sosLocalityFaceShift v (cubeBoundaryBond c f, true)).1 := by
    obtain ⟨i, b⟩ := f
    cases b
    · change (c + v - TiltedIsing.unitVec i, i) = (c - TiltedIsing.unitVec i + v, i)
      congr 1
      abel
    · rfl
  rw [hf]
  exact shift_projectedTriangles v (cubeBoundaryBond c f, true) x

private theorem shift_projectCubeSet (v : Cube) (C : Set Cube) :
    projectCubeSet ((fun c : Cube => c + v) ⁻¹' C) =
      translateHex (diagProj v) ⁻¹' projectCubeSet C := by
  ext x
  constructor
  · rintro ⟨c, hc, hx⟩
    exact ⟨c + v, hc, (shift_cubeTriangle v c x).mp hx⟩
  · rintro ⟨c, hc, hx⟩
    let d := c - v
    have he : d + v = c := sub_add_cancel _ _
    refine ⟨d, ?_, (shift_cubeTriangle v d x).mpr (he.symm ▸ hx)⟩
    change d + v ∈ C
    rwa [he]

private theorem shift_planarClosure (v : Cube) (σ : Cube → Bool) (W : Set HexVertex) :
    interfaceReferenceTilingClosure (sosLocalitySpinShift v σ)
      (translateHex (diagProj v) ⁻¹' W) =
      sosLocalityFaceShift v ⁻¹' interfaceReferenceTilingClosure σ W := by
  ext q
  have ref : q ∈ orientedReferenceFaces (sosLocalitySpinShift v σ) ↔
      sosLocalityFaceShift v q ∈ orientedReferenceFaces σ := by
    simp only [orientedReferenceFaces, Set.mem_ofPred_eq, IsReferencePlaquette,
      sosLocalitySpinShift, sosLocalityFaceShift, Equiv.coe_fn_mk]
    rw [add_right_comm q.1.1]
  change (_ ∧ ∃ x ∈ projectedPlaquetteTriangles q.1, translateHex (diagProj v) x ∈ W) ↔
    (_ ∧ ∃ x ∈ projectedPlaquetteTriangles (sosLocalityFaceShift v q).1, x ∈ W)
  refine and_congr ref ⟨?_, ?_⟩
  · rintro ⟨x, hx, hW⟩
    exact ⟨_, (shift_projectedTriangles v q x).mp hx, hW⟩
  · rintro ⟨x, hx, hW⟩
    let E := edgeTranslationEquiv (diagProj v)
    obtain ⟨p, hp⟩ := E.surjective (x, x)
    have he : translateHex (diagProj v) p.1 = x := congrArg Prod.fst hp
    exact ⟨p.1, (shift_projectedTriangles v q p.1).mpr (he.symm ▸ hx), he.symm ▸ hW⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- All three actual spin differences and the assigned mask translate
-- together, so the tiling-closed expanded mask of each base component
-- translates by the same physical vector on the new reference.
theorem auxiliaryLiftFirst_planarExpandedComponent_translate
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (v : Cube) (C : H.overlapGraph.ConnectedComponent) :
    auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) ((H.shift_graphIso v).connectedComponentEquiv C) =
      sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarExpandedComponent H C := by
  unfold auxiliaryLiftFirstPlanarExpandedComponent
  rw [shift_componentFootprint, shift_baseChange]
  change interfaceReferenceTilingClosure (sosLocalitySpinShift v φ.spin)
      (projectedFootprintTriangleSupport (sosLocalityFaceShift v ⁻¹' H.componentFootprint C) ∪
        projectCubeSet ((fun c : Cube => c + v) ⁻¹' {c | auxiliaryLiftFirstPlanarBaseChange H C c})) = _
  rw [auxiliaryLiftFirst_projectedFootprint_preimage, shift_projectCubeSet, ← Set.preimage_union, shift_planarClosure]

/-- The actual expanded component reanchors by the same diagonal shift
as the old mask, retaining every cube in all three stage changes. -/
theorem auxiliaryLiftFirst_planarExpandedComponent_diagonalShift
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (k : ℤ) (C : H.overlapGraph.ConnectedComponent) :
    let v : Cube := (k, k, k)
    auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) ((H.shift_graphIso v).connectedComponentEquiv C) =
      sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarExpandedComponent H C := by
  exact auxiliaryLiftFirst_planarExpandedComponent_translate H (k, k, k) C

/-- Physical translation preserves the enlarged overlap graph and its exact masks. -/
theorem auxiliaryLiftFirst_planarExpandedGraph_translate {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (v : Cube) :
    ∃ I : auxiliaryLiftFirstPlanarExpandedGraph H ≃g auxiliaryLiftFirstPlanarExpandedGraph (H.shift v),
      ∀ C, auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (I C) =
        sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarExpandedComponent H C := by
  let e := (H.shift_graphIso v).connectedComponentEquiv
  have expanded (C : H.overlapGraph.ConnectedComponent) :
      auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (e C) =
        sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarExpandedComponent H C :=
    auxiliaryLiftFirst_planarExpandedComponent_translate H v C
  have hNonempty (S : Set OrientedReferenceFace) :
      (sosLocalityFaceShift v ⁻¹' S).Nonempty ↔ S.Nonempty := by
    refine ⟨fun ⟨q, hq⟩ => ⟨_, hq⟩, ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨r, rfl⟩ := (sosLocalityFaceShift v).surjective q
    exact ⟨r, hq⟩
  let I : auxiliaryLiftFirstPlanarExpandedGraph H ≃g auxiliaryLiftFirstPlanarExpandedGraph (H.shift v) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (e a ≠ e b ∧ (auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (e a) ∩
          auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (e b)).Nonempty) ↔
          (a ≠ b ∧ (auxiliaryLiftFirstPlanarExpandedComponent H a ∩
            auxiliaryLiftFirstPlanarExpandedComponent H b).Nonempty)
        rw [e.injective.ne_iff, expanded, expanded, ← Set.preimage_inter, hNonempty] }
  exact ⟨I, expanded⟩

/-- Diagonal reanchoring preserves the enlarged overlap graph and its exact masks. -/
theorem auxiliaryLiftFirst_planarExpandedGraph_diagonalShift {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (k : ℤ) :
    let v : Cube := (k, k, k)
    ∃ I : auxiliaryLiftFirstPlanarExpandedGraph H ≃g auxiliaryLiftFirstPlanarExpandedGraph (H.shift v),
      ∀ C, auxiliaryLiftFirstPlanarExpandedComponent (H.shift v) (I C) =
        sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarExpandedComponent H C := by
  exact auxiliaryLiftFirst_planarExpandedGraph_translate H (k, k, k)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- A physical diagonal change of lift sends every actual normalized
-- planar block on T to a normalized block on exactly the same tile set.
theorem auxiliaryLiftFirst_planarWindowBlock_diagonalShift
    {φ : PlanarFootprintReference} (T : Finset (HexVertex × HexVertex))
    (B : AuxiliaryLiftFirstPlanarWindowBlock φ T) (k : ℤ) :
    let v : Cube := (k, k, k)
    ∃ B' : AuxiliaryLiftFirstPlanarWindowBlock (planarHistory_referenceShift v φ) T,
      B'.val.val = B.val.val.shift v := by
  intro v
  let H := B.val.val
  let H' := H.shift v
  obtain ⟨I, hI⟩ := auxiliaryLiftFirst_planarExpandedGraph_diagonalShift H k
  refine ⟨⟨⟨H', I.connected_iff.mp B.val.property⟩, ?_⟩, rfl⟩
  intro C
  obtain ⟨D, rfl⟩ := I.surjective C
  rw [hI, auxiliaryLiftFirst_planarTriangleSupport_diagonalShift]
  exact B.property D

/-- The triangle support of a translated window is the pullback under
the inverse translation of its original triangle support. -/
theorem auxiliaryLiftFirst_translatedPattern_support (t : HexCoord) (T : Finset (HexVertex × HexVertex)) :
    (triangleSupport (translatedPattern (-t) T) : Set HexVertex) =
      translateHex t ⁻¹' (triangleSupport T : Set HexVertex) := by
  ext x
  simp only [Set.mem_preimage, Finset.mem_coe, mem_triangleSupport_iff]
  have inv (e : HexVertex × HexVertex) : translatedEdge t (translatedEdge (-t) e) = e := by
    simpa only [neg_neg] using translatedEdge_inverse (-t) e
  constructor
  · rintro ⟨f, hf, hx⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hf
    exact ⟨e, he, hx.elim
      (fun h => Or.inl ((congrArg (translateHex t) h).trans (congrArg Prod.fst (inv e))))
      (fun h => Or.inr ((congrArg (translateHex t) h).trans (congrArg Prod.snd (inv e))))⟩
  · rintro ⟨e, he, hx⟩
    refine ⟨translatedEdge (-t) e, Finset.mem_map_of_mem (edgeTranslationEquiv (-t)).toEmbedding he, ?_⟩
    exact hx.elim
      (fun h => Or.inl (translateHex_injective t (h.trans (congrArg Prod.fst (inv e)).symm)))
      (fun h => Or.inr (translateHex_injective t (h.trans (congrArg Prod.snd (inv e)).symm)))

-- Statement (Definition 3.27 [`def:interface-perturbation`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Translation by an arbitrary physical vector transports an actual
-- normalized block to the translated tile pattern of the shifted reference.
theorem auxiliaryLiftFirst_planarWindowBlock_translate
    {φ : PlanarFootprintReference} (T : Finset (HexVertex × HexVertex))
    (B : AuxiliaryLiftFirstPlanarWindowBlock φ T) (v : Cube) :
    ∃ B' : AuxiliaryLiftFirstPlanarWindowBlock (planarHistory_referenceShift v φ)
        (translatedPattern (-diagProj v) T),
      B'.val.val = B.val.val.shift v := by
  let H := B.val.val
  obtain ⟨I, hI⟩ := auxiliaryLiftFirst_planarExpandedGraph_translate H v
  refine ⟨⟨⟨H.shift v, I.connected_iff.mp B.val.property⟩, ?_⟩, rfl⟩
  intro C
  obtain ⟨D, rfl⟩ := I.surjective C
  rw [hI, auxiliaryLiftFirst_projectedFootprint_preimage, auxiliaryLiftFirst_translatedPattern_support]
  exact Set.preimage_mono (B.property D)

end
end TiltedIsing.Impl.RG
