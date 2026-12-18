-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarNormalized
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Actual sorting dots in the planar expanded window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem planarFace_in_sheet_of_created {W : Set HexVertex} {φ τ : Cube → Bool}
    (hτ : ∀ c, τ c ≠ φ c → IsWCube W c)
    {q : OrientedReferenceFace} (h : q ∈ orientedReferenceFaces τ)
    (hn : q ∉ orientedReferenceFaces φ) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  by_cases hl : τ q.1.1 = φ q.1.1
  · have hr : τ (q.1.1 + TiltedIsing.unitVec q.1.2) ≠ φ (q.1.1 + TiltedIsing.unitVec q.1.2) := by
      intro hr
      apply hn
      rcases h with ⟨h₁, h₂⟩
      exact ⟨fun he => h₁ (hl.trans (he.trans hr.symm)), hl.symm.trans h₂⟩
    intro v hv
    obtain ⟨k, hk⟩ := face_mem_hexTri_succ q.1.1 q.1.2 v hv
    exact hk ▸ hτ _ hr k
  · intro v hv
    obtain ⟨k, hk⟩ := face_mem_hexTri q.1.1 q.1.2 v hv
    exact hk ▸ hτ _ hl k

private theorem planarAssigned_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    (d : H.BaseObject) {q : OrientedReferenceFace}
    (hq : q ∈ H.assignedFootprint d) (href : q ∈ orientedReferenceFaces φ.spin) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  let C := H.overlapGraph.connectedComponentMk d
  have hC : q ∈ H.componentFootprint C :=
    Set.mem_iUnion₂.mpr ⟨d, rfl, hq⟩
  obtain ⟨a, ha⟩ := projectedPlaquetteTriangles_nonempty q.1
  have he : q ∈ auxiliaryLiftFirstPlanarExpandedComponent H C :=
    ⟨href, a, ha, Or.inl ⟨q, hC, by simpa [projectedPlaquetteTriangles] using ha⟩⟩
  exact fun v hv => hW C ⟨q, he, by simpa [projectedPlaquetteTriangles] using hv⟩

private theorem planarLowerAssigned_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    (d : H.lower.Defect) {q : OrientedReferenceFace}
    (hq : q ∈ H.lower.assignedFootprint d) (href : q ∈ orientedReferenceFaces φ.spin) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W :=
  planarAssigned_in_expanded H hW (.inl (H.lower.overlapGraph.connectedComponentMk d))
    (Set.mem_iUnion₂.mpr ⟨d, rfl, hq⟩) href

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The entire planar outer sorting collar lies over the expanded window.
theorem auxiliaryLiftFirst_planarOuterCollar_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    {c : Cube} (hc : H.lower.intermediate.val c ≠ φ.spin c)
    {q : OrientedReferenceFace}
    (hq : q ∈ axisReferenceFootprint 0 φ.spin (nbhd2 {axisPlanePoint 0 c})) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  by_contra! hn
  obtain ⟨v, hv, hvW⟩ := hn
  apply hc
  apply H.lower.outerPatch.2 c
  intro a hm ha
  have hsub : ({axisPlanePoint 0 c} : Set Square) ⊆ axisDefectSupport 0 a.val.val φ.spin :=
    Set.singleton_subset_iff.mpr ha
  have ht : q ∈ H.lower.outerFootprint ⟨a, hm⟩ :=
    ⟨hq.1, nbhd2_mono_of_subset hsub hq.2.1, nbhd2_mono_of_subset hsub hq.2.2⟩
  exact (hvW (planarLowerAssigned_in_expanded H hW (.inl ⟨a, hm⟩) ht hq.1 v hv)).elim

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Real inner sorting collars use their intermediate faces. Common faces
-- are assigned directly and newly created faces are incident to a change.
theorem auxiliaryLiftFirst_planarInnerCollar_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    (hT : ∀ x, H.lower.intermediate.val x ≠ φ.spin x → IsWCube W x)
    {c : Cube} (hc : H.lower.finalState.val c ≠ H.lower.intermediate.val c)
    {q : OrientedReferenceFace} (hq : q ∈
      axisReferenceFootprint 1 H.lower.intermediate.val (nbhd2 {axisPlanePoint 1 c})) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  by_cases href : q ∈ orientedReferenceFaces φ.spin
  · by_contra! hn
    obtain ⟨v, hv, hvW⟩ := hn
    apply hc
    apply H.lower.innerPatch.2 c
    intro a hm ha
    have hsub : ({axisPlanePoint 1 c} : Set Square) ⊆
        axisDefectSupport 1 a.val.val H.lower.intermediate.val := Set.singleton_subset_iff.mpr ha
    have ht : q ∈ H.lower.innerFootprint ⟨a, hm⟩ :=
      ⟨hq.1, nbhd2_mono_of_subset hsub hq.2.1, nbhd2_mono_of_subset hsub hq.2.2⟩
    have hq' : q ∈ H.lower.carriedFootprint ⟨a, hm⟩ :=
      Set.mem_iUnion₂.mpr ⟨q, ht, Or.inl ⟨rfl, hq.1, href⟩⟩
    exact hvW (planarLowerAssigned_in_expanded H hW (.inr ⟨a, hm⟩) hq' href v hv)
  · exact planarFace_in_sheet_of_created hT hq.1 href

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The same test applies to the SOS reference of a third-stage collar,
-- with common faces read in the assigned vertical footprint.
theorem auxiliaryLiftFirst_planarThirdCollar_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) {W : Set HexVertex}
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆ W)
    (hF : ∀ x, H.lower.finalState.val x ≠ φ.spin x → IsWCube W x)
    {c : Cube} (hc : H.interface.val c ≠ H.lower.finalState.val c)
    {q : OrientedReferenceFace} (hq : q ∈
      axisReferenceFootprint 2 H.lower.finalState.val (nbhd2 {axisPlanePoint 2 c})) :
    ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ W := by
  by_cases href : q ∈ orientedReferenceFaces φ.spin
  · by_contra! hn
    obtain ⟨v, hv, hvW⟩ := hn
    apply hc
    apply H.patch.2 c
    intro a hm ha
    have hsub : ({axisPlanePoint 2 c} : Set Square) ⊆
        axisDefectSupport 2 a.val.val H.lower.finalState.val := Set.singleton_subset_iff.mpr ha
    have ht : q ∈ H.assignedFootprint (.inr ⟨a, hm⟩) :=
      ⟨href, nbhd2_mono_of_subset hsub hq.2.1, nbhd2_mono_of_subset hsub hq.2.2⟩
    exact hvW (planarAssigned_in_expanded H hW (.inr ⟨a, hm⟩) ht href v hv)
  · exact planarFace_in_sheet_of_created hF hq.1 href

end
end TiltedIsing.Impl.RG
