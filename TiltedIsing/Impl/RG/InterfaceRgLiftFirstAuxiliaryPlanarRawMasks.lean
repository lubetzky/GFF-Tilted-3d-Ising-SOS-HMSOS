-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseOwners

/-! # Complete raw masks of the planar sorting components -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem actualPlanarComponent {D : Type} (F : Finset D) (i : Fin 3)
    (τ σ : Cube → Bool) (state : D → Cube → Bool)
    (sep : ∀ d ∈ F, ∀ e ∈ F, d ≠ e →
      ∀ u ∈ axisDefectSupport i (state d) τ, ∀ v ∈ axisDefectSupport i (state e) τ,
        ¬ (u = v ∨ SqStarAdj u v))
    (conn : ∀ d ∈ F, SqStarConnected (axisDefectSupport i (state d) τ))
    (on : ∀ d ∈ F, ∀ c, axisPlanePoint i c ∈ axisDefectSupport i (state d) τ → σ c = state d c)
    (off : ∀ c, (∀ d ∈ F, axisPlanePoint i c ∉ axisDefectSupport i (state d) τ) → σ c = τ c)
    (r : Square) (hr : r ∈ axisDefectSupport i σ τ) :
    ∃ d ∈ F, liftFirstSupportComponent (axisDefectSupport i σ τ) r = axisDefectSupport i (state d) τ := by
  let supp (d : D) := axisDefectSupport i (state d) τ
  let E := axisDefectSupport i σ τ
  have cover (z : Square) : z ∈ E ↔ ∃ d ∈ F, z ∈ supp d := by
    change z ∈ axisDefectSupport i σ τ ↔ _
    rw [axisDefectSupport_eq_changedCube_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_contra! hn
      exact hc (off c hn)
    · rintro ⟨d, hd, hz⟩
      change z ∈ axisDefectSupport i (state d) τ at hz
      rw [axisDefectSupport_eq_changedCube_image] at hz
      obtain ⟨c, hc, rfl⟩ := hz
      exact ⟨c, (on d hd c (axisDefectSupport_of_spin_ne i _ _ c hc)).trans_ne hc, rfl⟩
  obtain ⟨d, hd, hdr⟩ := (cover r).mp hr
  refine ⟨d, hd, ?_⟩
  ext z
  constructor
  · rintro ⟨hmem, h⟩
    clear hmem
    induction h with
    | refl => exact hdr
    | @tail u v _ huv ih =>
      obtain ⟨e, he, hv⟩ := (cover v).mp huv.2.1
      have eq : d = e := by
        by_contra ne
        exact sep d hd e he ne u ih v hv (Or.inr huv.2.2)
      exact eq.symm ▸ hv
  · intro hz
    have sub (z : Square) (hz : z ∈ supp d) : z ∈ E := (cover z).mpr ⟨d, hd, hz⟩
    exact ⟨sub z hz, Relation.ReflTransGen.mono
      (fun u v h => ⟨sub u h.1, sub v h.2.1, h.2.2⟩) r z (conn d hd hdr hz)⟩

private theorem actualAssignedMask {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    (d : H.BaseObject) {q : OrientedReferenceFace} (hq : q ∈ H.assignedFootprint d)
    (href : q ∈ orientedReferenceFaces φ.spin) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  let C := H.overlapGraph.connectedComponentMk d
  have hC : q ∈ H.componentFootprint C := Set.mem_iUnion₂.mpr ⟨d, rfl, hq⟩
  intro v hv
  exact hW C ⟨q, ⟨href, v, hv, Or.inl ⟨q, hC, (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩⟩,
    (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩

private theorem actualPlanarFace_of_new {W : Set HexVertex} {φ τ : Cube → Bool}
    (hτ : ∀ c, τ c ≠ φ c → IsWCube W c) {q : OrientedReferenceFace}
    (h : q ∈ orientedReferenceFaces τ) (hn : q ∉ orientedReferenceFaces φ) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  by_cases hl : τ q.1.1 = φ q.1.1
  · have hr : τ (q.1.1 + TiltedIsing.unitVec q.1.2) ≠ φ (q.1.1 + TiltedIsing.unitVec q.1.2) := by
      intro hr
      exact hn ((orientedReferenceFaces_mem_congr τ φ q hl hr).mp h)
    intro v hv
    obtain ⟨j, hj⟩ := face_mem_hexTri_succ q.1.1 q.1.2 v hv
    exact hj ▸ hτ _ hr j
  · intro v hv
    obtain ⟨j, hj⟩ := face_mem_hexTri q.1.1 q.1.2 v hv
    exact hj ▸ hτ _ hl j

-- Statement (§3.2 [`sec:sos`]; §3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The whole collar of each actual planar component lies over the
-- expanded window in the references needed to read its assigned mask.
theorem auxiliaryLiftFirst_planarHistory_rawMasks_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W) :
    let ok (i : Fin 3) (σ τ ψ : Cube → Bool) :=
      ∀ r ∈ axisDefectSupport i σ τ,
        ∀ f ∈ liftFirstComponentFaces i ψ (axisDefectSupport i σ τ) r,
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W
    ok 0 H.lower.intermediate.val φ.spin φ.spin ∧
      ok 1 H.lower.finalState.val H.lower.intermediate.val H.lower.intermediate.val ∧
      ok 2 H.interface.val H.lower.finalState.val φ.spin := by
  intro ok
  refine ⟨?_, ?_, ?_⟩
  · intro r hr f hf
    obtain ⟨d, hd, he⟩ := actualPlanarComponent H.lower.outerDefects 0 φ.spin H.lower.intermediate.val
      (fun d => d.val.val) H.lower.outerSeparated (fun d _ => d.property.2.2.2)
      H.lower.outerPatch.1 H.lower.outerPatch.2 r hr
    let a : H.lower.Defect := .inl ⟨d, hd⟩
    have hf' : f ∈ H.lower.assignedFootprint a := by
      change f ∈ axisReferenceFootprint 0 φ.spin (nbhd2 _) at hf
      rw [he] at hf
      exact hf
    exact actualAssignedMask H hW (.inl (H.lower.overlapGraph.connectedComponentMk a))
      (Set.mem_iUnion₂.mpr ⟨a, rfl, hf'⟩) hf.1
  · intro r hr f hf
    by_cases href : f ∈ orientedReferenceFaces φ.spin
    · obtain ⟨d, hd, he⟩ := actualPlanarComponent H.lower.innerDefects 1 H.lower.intermediate.val H.lower.finalState.val
        (fun d => d.val.val) H.lower.innerSeparated (fun d _ => d.property.2.2.2)
        H.lower.innerPatch.1 H.lower.innerPatch.2 r hr
      have hin : f ∈ H.lower.innerFootprint ⟨d, hd⟩ := by
        change f ∈ axisReferenceFootprint 1 H.lower.intermediate.val (nbhd2 _) at hf
        rw [he] at hf
        exact hf
      let a : H.lower.Defect := .inr ⟨d, hd⟩
      have hcar : f ∈ H.lower.assignedFootprint a :=
        Set.mem_iUnion₂.mpr ⟨f, hin, Or.inl ⟨rfl, hf.1, href⟩⟩
      exact actualAssignedMask H hW (.inl (H.lower.overlapGraph.connectedComponentMk a))
        (Set.mem_iUnion₂.mpr ⟨a, rfl, hcar⟩) href
    · exact actualPlanarFace_of_new
        (fun c hc => auxiliaryLiftFirst_planarHistory_changes_in_expanded H hW c (Or.inl hc)) hf.1 href
  · intro r hr f hf
    obtain ⟨d, hd, he⟩ := actualPlanarComponent H.vertical 2 H.lower.finalState.val H.interface.val
      (fun d => d.val.val) H.separated (fun d _ => d.property.2.2.2) H.patch.1 H.patch.2 r hr
    have hf' : f ∈ H.assignedFootprint (.inr ⟨d, hd⟩) := by
      change f ∈ axisReferenceFootprint 2 φ.spin (nbhd2 _) at hf
      rw [he] at hf
      exact hf
    exact actualAssignedMask H hW (.inr ⟨d, hd⟩) hf' hf.1

end
end TiltedIsing.Impl.RG
