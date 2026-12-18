-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartOldFootprint
import TiltedIsing.Impl.Interface.InterfacePlanarSwapChanges

/-! # One expanded face pattern for the two actual families

The old footprint and all three planar spin changes are preserved by the
swap. Closing the resulting triangle set uses only the common physical
reference faces when it closes inside the chart (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem referenceClosure_eq_of_common_faces
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    {ψ : PeriodicTorusSurface n' a' b'} (hψ : IsMonotoneSurface ψ.1)
    (S : Set HexVertex) (hS : interfaceReferenceTilingClosure φ.1 S ⊆ orientedReferenceFaces ψ.1) :
    interfaceReferenceTilingClosure ψ.1 S = interfaceReferenceTilingClosure φ.1 S := by
  apply Set.Subset.antisymm
  · rintro q ⟨hq, t, ht, htS⟩
    obtain ⟨p, hp, hpt⟩ := interfaceReferenceTilingClosure_covers hφ S htS
    have hpass := hS hp
    have hqface := (orientedReferenceFace_positive_of_monotone ψ.1 hψ q hq).2
    have hpface := (orientedReferenceFace_positive_of_monotone ψ.1 hψ p hpass).2
    obtain ⟨e, _, he⟩ := (monotoneSurface_isPerfectMatching ψ.1
      (periodicReference_monotone3 ψ hψ) ((planarHistory_reference ψ hψ).ends)).2.2 t
    have hq' : plaquetteEdge q.1.1 q.1.2 = e :=
      he _ ⟨⟨⟨q.1, hqface⟩, rfl⟩, by simpa [projectedPlaquetteTriangles] using ht⟩
    have hp' : plaquetteEdge p.1.1 p.1.2 = e :=
      he _ ⟨⟨⟨p.1, hpface⟩, rfl⟩, hpt⟩
    exact orientedReferenceFaces_projection_injOn ψ hψ hpass hq (hp'.trans hq'.symm) ▸ hp
  · intro q hq
    exact ⟨hS hq, hq.2⟩

/-- The planar expansion of a finite history using all of its actual
lower components and third-stage defects. -/
def interfacePlanarExpandedAtomFaces {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) : Set OrientedReferenceFace :=
  interfaceExpandedFootprintFromData φ.spin (⋃ d, H.assignedFootprint d)
    H.lower.intermediate.1 H.lower.finalState.1 H.interface.1

/-- A paired atom's old footprints are the images of its planar
assigned faces under the two chart projections. -/
theorem interfaceAtomChartSwap_old_orbits
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (H : InterfaceAtomChartSwap ch ch' P hψP o r z z') :
    interfaceBudgetComponentProjectedFootprint z =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' (⋃ d, H.history.assignedFootprint d) ∧
    interfaceBudgetComponentProjectedFootprint z' =
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' (⋃ d, H.history.assignedFootprint d) := by
  let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H.history P
    H.lowerFootprint hψP H.verticalFootprint
  let e := interfacePlanarSwap_baseEquiv H.history P H.lowerFootprint
    (show P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin from hψP) H.verticalFootprint
  have hbase : (⋃ d, H'.assignedFootprint d) = ⋃ d, H.history.assignedFootprint d := by
    calc
      (⋃ d, H'.assignedFootprint d) = ⋃ d : H.history.BaseObject, H'.assignedFootprint (e d) :=
        (e.surjective.iUnion_comp H'.assignedFootprint).symm
      _ = _ := Set.iUnion_congr (fun d =>
        interfacePlanarSwap_baseEquiv_footprint (ψ := planarHistory_reference ψ hψ)
          H.history P H.lowerFootprint hψP H.verticalFootprint d)
  obtain ⟨⟨G₀⟩, ⟨G₁⟩, ⟨G₀'⟩, ⟨G₁'⟩, hf, hf', hi, hi', _, _⟩ := H.lowerGeometry
  have hbuf (d : ↥H.history.vertical) (x : Square)
      (hx : x ∈ nbhd2 (axisDefectSupport 2 d.1.1.1 H.history.lower.finalState.1)) :
      x ∈ ch.V 2 ∩ ch'.V 2 ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ ch.V 2 ∩ ch'.V 2 := by
    refine ⟨H.verticalBuffer d x hx x (by simp [sqStarDist_eq_supDist]), fun j => ?_⟩
    apply H.verticalBuffer d x hx
    fin_cases j <;> simp [sqStarDist_eq_supDist, verticalNeighbor]
  have hp₀ := interfaceAtom_oldFootprint_orbits_of_chart ch H.history H.lowerConfined
    H.verticalConfined z H.leftCopy (fun d x hx => ⟨(hbuf d x hx).1.1, fun j => ((hbuf d x hx).2 j).1⟩)
    G₀ G₁ hf hi
  have hb' (d : ↥H'.vertical) (x : Square)
      (hx : x ∈ nbhd2 (axisDefectSupport 2 d.1.1.1 H'.lower.finalState.1)) :
      x ∈ ch'.V 2 ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ ch'.V 2 := by
    have hd : d.1 ∈ interfacePlanarSwap_family H.history P H.lowerFootprint hψP H.verticalFootprint := d.2
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hd
    have he : axisDefectSupport 2 d.1.1.1 H'.lower.finalState.1 =
        axisDefectSupport 2 s.1.1.1 H.history.lower.finalState.1 := by
      change axisDefectSupport 2 d.1.1.1 (H.history.lower.rebaseFinal _) = _
      rw [← hs]
      exact interfacePlanarSwap_defect_support H.history P H.lowerFootprint hψP s (H.verticalFootprint s)
    rw [he] at hx
    exact ⟨(hbuf s x hx).1.2, fun j => ((hbuf s x hx).2 j).2⟩
  have hp₁ := interfaceAtom_oldFootprint_orbits_of_chart ch' H' H.lowerConfined'
    H.verticalConfined' z' H.rightCopy hb' G₀' G₁' hf' hi'
  exact ⟨hp₀, hp₁.trans (congrArg (Set.image (quotientOrientedFace
    (tiltedTorusQuotientCarrier n' a' b'))) hbase)⟩

/-- A paired atom's actual expanded face orbits are the projections of a
single planar face set whenever its planar closure is in the common patch. -/
theorem interfaceAtomChartSwap_expanded_orbits_of_common_faces
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (H : InterfaceAtomChartSwap ch ch' P hψP o r z z')
    (hF : interfacePlanarExpandedAtomFaces H.history ⊆ orientedReferenceFaces ψ.1) :
    (interfacePerturbedExpandedPattern z : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfacePlanarExpandedAtomFaces H.history ∧
    (interfacePerturbedExpandedPattern z' : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' interfacePlanarExpandedAtomFaces H.history := by
  let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H.history P
    H.lowerFootprint hψP H.verticalFootprint
  let e := interfacePlanarSwap_baseEquiv H.history P H.lowerFootprint
    (show P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin from hψP) H.verticalFootprint
  have hbase : (⋃ d, H'.assignedFootprint d) = ⋃ d, H.history.assignedFootprint d := by
    calc
      (⋃ d, H'.assignedFootprint d) = ⋃ d : H.history.BaseObject, H'.assignedFootprint (e d) :=
        (e.surjective.iUnion_comp H'.assignedFootprint).symm
      _ = _ := Set.iUnion_congr (fun d =>
        interfacePlanarSwap_baseEquiv_footprint (ψ := planarHistory_reference ψ hψ)
          H.history P H.lowerFootprint hψP H.verticalFootprint d)
  have hEq : interfacePlanarExpandedAtomFaces H' = interfacePlanarExpandedAtomFaces H.history := by
    change interfaceReferenceTilingClosure ψ.1
        (projectedFootprintTriangleSupport (⋃ d, H'.assignedFootprint d) ∪
          projectCubeSet {c | H'.lower.intermediate.1 c ≠ ψ.1 c} ∪
          projectCubeSet {c | H'.lower.finalState.1 c ≠ ψ.1 c} ∪
          projectCubeSet {c | H'.interface.1 c ≠ ψ.1 c}) = _
    have h₀ := H.history.lower.rebase_intermediate_changes (planarHistory_reference ψ hψ)
      P H.lowerFootprint hψP
    have h₁ := H.history.lower.rebase_final_changes (planarHistory_reference ψ hψ)
      P H.lowerFootprint hψP
    have h₂ := interfacePlanarSwap_complete_changes (ψ := planarHistory_reference ψ hψ)
      H.history P H.lowerFootprint hψP H.verticalFootprint
    change {c | H'.lower.intermediate.1 c ≠ ψ.1 c} = _ at h₀
    change {c | H'.lower.finalState.1 c ≠ ψ.1 c} = _ at h₁
    change {c | H'.interface.1 c ≠ ψ.1 c} = _ at h₂
    rw [hbase, h₀, h₁, h₂]
    exact referenceClosure_eq_of_common_faces hφ hψ _ hF
  obtain ⟨hp₀, hp₁⟩ := interfaceAtomChartSwap_old_orbits H
  have hp₁' : interfaceBudgetComponentProjectedFootprint z' =
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' (⋃ d, H'.assignedFootprint d) := by
    rw [hbase]
    exact hp₁
  simp only [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  refine ⟨interfaceAtom_expanded_orbits_of_copy_and_footprint ch H.history H.lowerConfined
    H.verticalConfined z H.leftCopy _ hp₀, ?_⟩
  rw [← hEq]
  exact interfaceAtom_expanded_orbits_of_copy_and_footprint ch' H' H.lowerConfined'
    H.verticalConfined' z' H.rightCopy _ hp₁'

end
end TiltedIsing.Impl.Interface
