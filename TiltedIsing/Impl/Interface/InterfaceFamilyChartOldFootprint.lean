-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartExpandedCopy
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartVerticalFootprint
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierTests
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierInverse

/-! # Old footprint of the actual copied atom

The lower components retain their assigned face orbits and each copied
third-stage defect retains the full dot-and-wall footprint. Their union
is the base footprint used in the expanded construction (§3.3.3 [`sec:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- In an embedded chart the actual copied atom's old footprint is the
projection of the union of its planar base-object footprints. -/
theorem interfaceAtom_oldFootprint_orbits_of_chart
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (hz : z.history = interfaceCopyHistory ch H hlow hvert)
    (hb : ∀ e : ↥H.vertical, ∀ x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1),
      x ∈ ch.V 2 ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ ch.V 2) :
    let h := planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩
    ∀ (_G₀ : PlanarHistoryFootprintEmbedding n a b 0 (ch.W : Set Cube) h.OuterDefect
        (fun d => axisDefectSupport 0 d.1.1.1 φ.1))
      (_G₁ : PlanarHistoryFootprintEmbedding n a b 1 (ch.W : Set Cube) h.InnerDefect
        (fun d => axisDefectSupport 1 d.1.1.1 h.intermediate.1))
      (_hfaces : ∀ d, ∀ q ∈ h.innerFootprint d,
        q.1.1 ∈ ch.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch.T)
      (_hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) h.footprint),
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceProposedGroupFootprint z =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' (⋃ d, H.assignedFootprint d) := by
  intro h G₀ G₁ hfaces hinj
  let qFace := quotientOrientedFace (tiltedTorusQuotientCarrier n a b)
  let X := interfaceCopyHistory ch H hlow hvert
  have hatom : interfaceProposedGroupFootprint z =
      (⋃ C : (historyOverlapGraph X.lower).ConnectedComponent, historyFootprint X.lower C) ∪
      (⋃ d : ↥X.verticalDefects, axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.1.support))) := by
    have he : interfaceProposedGroupFootprint z =
        (⋃ C : (historyOverlapGraph z.history.lower).ConnectedComponent, historyFootprint z.history.lower C) ∪
        (⋃ d : ↥z.history.verticalDefects, axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.1.support))) := by
      ext q
      rw [mem_interfaceProposedGroupFootprint_iff]
      simp only [Set.mem_union, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [he, hz]
  have hplane : (⋃ d, H.assignedFootprint d) =
      (⋃ C : H.lower.overlapGraph.ConnectedComponent, H.lower.componentFootprint C) ∪
      (⋃ d : ↥H.vertical, axisReferenceFootprint 2 φ.1
        (nbhd2 (axisDefectSupport 2 d.1.1.1 H.lower.finalState.1))) := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨C | d, hm⟩
      · exact Or.inl ⟨C, hm⟩
      · exact Or.inr ⟨d, hm⟩
    · rintro (⟨C, hm⟩ | ⟨d, hm⟩)
      · exact ⟨.inl C, hm⟩
      · exact ⟨.inr d, hm⟩
  have hlower :
      qFace '' (⋃ C : (historyOverlapGraph X.lower).ConnectedComponent, historyFootprint X.lower C) =
      qFace '' (⋃ C : H.lower.overlapGraph.ConnectedComponent, H.lower.componentFootprint C) := by
    let e := (planarHistory_copyHistory_graphIso_of_embedding φ hφ (ch.W : Set Cube) ch.T
      ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
      (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
      (fun j => ch.transverse_inj (j.castAdd 1)) h G₀ G₁ hfaces hinj).connectedComponentEquiv
    have hlocal :
        qFace '' (⋃ C : (historyOverlapGraph X.lower).ConnectedComponent, historyFootprint X.lower C) =
        qFace '' (⋃ C : h.overlapGraph.ConnectedComponent, h.componentFootprint C) := by
      simp only [Set.image_iUnion]
      calc
        (⋃ C : (historyOverlapGraph X.lower).ConnectedComponent, qFace '' historyFootprint X.lower C) =
            ⋃ D : h.overlapGraph.ConnectedComponent, qFace '' historyFootprint X.lower (e D) :=
          (e.surjective.iUnion_comp (fun C => qFace '' historyFootprint X.lower C)).symm
        _ = _ := by
          apply Set.iUnion_congr
          intro C
          exact planarHistory_copyHistory_component_orbits_of_embedding φ hφ (ch.W : Set Cube) ch.T
            ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
            (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
            (fun j => ch.transverse_inj (j.castAdd 1)) h G₀ G₁ hfaces hinj C
    rw [hlocal]
    congr 1
    have he : planarHistory_forget φ ch.W hφ h = H.lower :=
      planarHistory_forget_localize φ ch.W hφ ⟨H.lower, hlow⟩
    rw [← show (⋃ C : (planarHistory_forget φ ch.W hφ h).overlapGraph.ConnectedComponent,
        (planarHistory_forget φ ch.W hφ h).componentFootprint C) =
      (⋃ C : H.lower.overlapGraph.ConnectedComponent, H.lower.componentFootprint C) by rw [he]]
    let u := (planarHistory_forgetGraphIso φ ch.W hφ h).connectedComponentEquiv
    rw [← u.surjective.iUnion_comp (fun C => (planarHistory_forget φ ch.W hφ h).componentFootprint C)]
    apply Set.iUnion_congr
    intro C
    exact (planarHistory_forget_componentFootprint φ ch.W hφ h C).symm
  have hvertOrbit :
      qFace '' (⋃ d : ↥X.verticalDefects,
        axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.1.support))) =
      qFace '' (⋃ e : ↥H.vertical, axisReferenceFootprint 2 φ.1
        (nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1))) := by
    rw [Set.image_iUnion, Set.image_iUnion]
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨e, he⟩ := interfaceCopyHistory_vertical_member_support ch H hlow hvert d
      refine ⟨e, ?_⟩
      rw [← verticalFootprint_orbits_of_embedded_support hφ d.1 (X.verticalNonempty d.1 d.2)
        _ (ch.V 2) he (ch.transverse_inj 2) (hb e)]
      exact hd
    · rintro ⟨e, he⟩
      obtain ⟨d, hd⟩ := interfaceCopyHistory_vertical_exists_member_support ch H hlow hvert e
      refine ⟨d, ?_⟩
      rw [verticalFootprint_orbits_of_embedded_support hφ d.1 (X.verticalNonempty d.1 d.2)
        _ (ch.V 2) hd (ch.transverse_inj 2) (hb e)]
      exact he
  change qFace '' interfaceProposedGroupFootprint z = _
  rw [hatom, hplane, Set.image_union, Set.image_union]
  exact congrArg₂ (· ∪ ·) hlower hvertOrbit

end
end TiltedIsing.Impl.Interface
