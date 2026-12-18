-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryFootprints
public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Reference faces removed by a lower history over an arbitrary period map

The cylinder copy of `Interface/HistoryPatch.lean`, `Interface/HistoryCarrier.lean` and
`Interface/RemovedFaces.lean`: every oriented face of the reference removed in forming the final
surface of a lower history lies in an assigned footprint (the proof of Proposition 3.25 [`prop:interface-positive-budget`],
over `Γ_M` by Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

theorem cylDefect_eq_off_support {i : Fin 3} {φ : Cube → Bool} (d : CylAxisDefect P i φ)
    (c : Cube) (hc : axisPlanePoint i c ∉ cylAxisSupportLift P i d.support) :
    d.configuration c = φ c := by
  by_contra hne
  exact hc (d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hne)

theorem combineCylAxisDefectFamily_eq_off_support {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F) (c : Cube)
    (hc : ∀ d ∈ F, axisPlanePoint i c ∉ cylAxisSupportLift P i d.support) :
    combineCylAxisDefectFamily P i φ F hF c = φ c := by
  unfold combineCylAxisDefectFamily
  dsimp only
  split
  · rename_i hh
    obtain ⟨d, hd, hdc⟩ := hh
    exact False.elim (hc d hd hdc)
  · rfl

theorem combineCylAxisDefectFamily_eq_on_support {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i φ) (hd : d ∈ F) (c : Cube)
    (hc : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support) :
    combineCylAxisDefectFamily P i φ F hF c = d.configuration c := by
  have huniq : ∀ e, e ∈ F ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : CylAxisSquareTorus P i) ∈ e.support →
      e = d := by
    intro e he
    by_contra hne
    exact hF e he.1 d hd hne _ he.2 _ hc (Or.inl rfl)
  have hu : ∃! e, e ∈ F ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : CylAxisSquareTorus P i) ∈ e.support :=
    ⟨d, ⟨hd, hc⟩, huniq⟩
  unfold combineCylAxisDefectFamily
  dsimp only
  split
  · change (Classical.choose hu).configuration c = d.configuration c
    exact congrArg (fun e : CylAxisDefect P i φ => e.configuration c)
      (huniq _ (Classical.choose_spec hu).1)
  · rename_i hn
    exact False.elim (hn ⟨d, hd, hc⟩)

theorem combineCylAxisDefectFamily_eq_of_others_absent {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i φ) (hd : d ∈ F) (c : Cube)
    (hc : ∀ e ∈ F, e ≠ d → axisPlanePoint i c ∉ cylAxisSupportLift P i e.support) :
    combineCylAxisDefectFamily P i φ F hF c = d.configuration c := by
  by_cases hdc : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · exact combineCylAxisDefectFamily_eq_on_support F hF d hd c hdc
  · rw [combineCylAxisDefectFamily_eq_off_support F hF c]
    · exact (cylDefect_eq_off_support d c hdc).symm
    · intro e he
      by_cases hed : e = d
      · subst hed; exact hdc
      · exact hc e he hed

theorem cylSeparated_defects_avoid_incident_face {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (d e : CylAxisDefect P i φ) (hd : d ∈ F) (he : e ∈ F) (hne : d ≠ e) (q : Bond)
    (hdq : axisPlanePoint i q.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i (q.1 + TiltedIsing.unitVec q.2) ∈ cylAxisSupportLift P i d.support) :
    axisPlanePoint i q.1 ∉ cylAxisSupportLift P i e.support ∧
      axisPlanePoint i (q.1 + TiltedIsing.unitVec q.2) ∉ cylAxisSupportLift P i e.support := by
  have hsep := hF d hd e he hne
  have hrel := axisBondColumns_related i q
  have forbid {x y : Square} (hx : x ∈ cylAxisSupportLift P i d.support)
      (hy : y ∈ cylAxisSupportLift P i e.support) (hxy : x = y ∨ SqStarAdj x y) : False := by
    apply hsep (QuotientAddGroup.mk x) hx (QuotientAddGroup.mk y) hy
    rcases hxy with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, rfl, rfl, hxy⟩
  constructor
  · intro heq
    rcases hdq with hdq | hdq
    · exact forbid hdq heq (Or.inl rfl)
    · exact forbid hdq heq (hrel.imp Eq.symm fun h => sqStarGraph.adj_symm h)
  · intro heq
    rcases hdq with hdq | hdq
    · exact forbid hdq heq hrel
    · exact forbid hdq heq (Or.inl rfl)

theorem combineCylAxisDefectFamily_face_congr {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i φ) (hd : d ∈ F) (q : OrientedReferenceFace)
    (hdq : axisPlanePoint i q.1.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ cylAxisSupportLift P i d.support) :
    q ∈ orientedReferenceFaces (combineCylAxisDefectFamily P i φ F hF) ↔
      q ∈ orientedReferenceFaces d.configuration := by
  apply orientedReferenceFaces_mem_congr
  · apply combineCylAxisDefectFamily_eq_of_others_absent F hF d hd
    intro e he hne
    exact (cylSeparated_defects_avoid_incident_face F hF d e hd he hne.symm q.1 hdq).1
  · apply combineCylAxisDefectFamily_eq_of_others_absent F hF d hd
    intro e he hne
    exact (cylSeparated_defects_avoid_incident_face F hF d e hd he hne.symm q.1 hdq).2

theorem cylAxisDefect_changedFace_incident {i : Fin 3} {φ : Cube → Bool}
    (d : CylAxisDefect P i φ) (q : OrientedReferenceFace)
    (hq : q ∈ cylAxisDefectAddedFaces d ∨ q ∈ cylAxisDefectRemovedFaces d) :
    axisPlanePoint i q.1.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ cylAxisSupportLift P i d.support := by
  by_contra h
  push Not at h
  have he := orientedReferenceFaces_mem_congr d.configuration φ q
    (cylDefect_eq_off_support d _ h.1) (cylDefect_eq_off_support d _ h.2)
  rcases hq with hq | hq
  · exact hq.2 (he.mp hq.1)
  · exact hq.2 (he.mpr hq.1)

/-- A face removed by a separated patch family is removed by one of its defects. -/
theorem combineCylAxisDefectFamily_removed_face {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ \
      orientedReferenceFaces (combineCylAxisDefectFamily P i φ F hF)) :
    ∃ d ∈ F, q ∈ cylAxisDefectRemovedFaces d := by
  have hinc : (∃ d ∈ F, axisPlanePoint i q.1.1 ∈ cylAxisSupportLift P i d.support) ∨
      (∃ d ∈ F, axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        cylAxisSupportLift P i d.support) := by
    by_contra hn
    push Not at hn
    have hf := orientedReferenceFaces_mem_congr
      (combineCylAxisDefectFamily P i φ F hF) φ q
      (combineCylAxisDefectFamily_eq_off_support F hF _ hn.1)
      (combineCylAxisDefectFamily_eq_off_support F hF _ hn.2)
    exact hq.2 (hf.mpr hq.1)
  obtain ⟨d, hd, htouch⟩ : ∃ d ∈ F,
      axisPlanePoint i q.1.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        cylAxisSupportLift P i d.support := by
    rcases hinc with ⟨d, hd, hc⟩ | ⟨d, hd, hc⟩
    · exact ⟨d, hd, Or.inl hc⟩
    · exact ⟨d, hd, Or.inr hc⟩
  refine ⟨d, hd, hq.1, ?_⟩
  intro hdq
  exact hq.2 ((combineCylAxisDefectFamily_face_congr F hF d hd q htouch).mpr hdq)

theorem cylAxisDefectRemovedFaces_subset {i : Fin 3} {φ : Cube → Bool}
    (d : CylAxisDefect P i φ) :
    cylAxisDefectRemovedFaces d ⊆
      axisReferenceFootprint i φ (nbhd2 (cylAxisSupportLift P i d.support)) := by
  intro q hq
  refine ⟨hq.1, ?_, ?_⟩
  all_goals
    have hd := cylAxisDefect_changedFace_incident d q (Or.inr hq)
    have hrel := axisBondColumns_related i q.1
    have hself (x : Square) : sqStarDist x x ≤ 2 := by
      simp [sqStarDist_eq_supDist]
    have hneighbor {x y : Square} (hxy : x = y ∨ SqStarAdj x y) : sqStarDist x y ≤ 2 := by
      rcases hxy with rfl | hxy
      · exact hself _
      · rw [sqStarDist_eq_supDist, hxy.2]; decide
  · rcases hd with hd | hd
    · exact mem_nbhd2_of_sqStarDist_le hd (hself _)
    · exact mem_nbhd2_of_sqStarDist_le hd (hneighbor hrel)
  · rcases hd with hd | hd
    · exact mem_nbhd2_of_sqStarDist_le hd
        (hneighbor (hrel.imp Eq.symm fun h => sqStarGraph.adj_symm h))
    · exact mem_nbhd2_of_sqStarDist_le hd (hself _)

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- Every face removed from the reference while forming the lower output belongs to an assigned
footprint of the history. -/
theorem cylHistory_removed_face_mem_assigned (h : CylTwoStepHistory P φ hφ)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ \ orientedReferenceFaces h.finalSurface) :
    ∃ d : CylHistoryDefect h, q ∈ cylHistoryAssignedFootprint h d := by
  by_cases hH : q ∈ orientedReferenceFaces h.intermediate
  · have hr : q ∈ orientedReferenceFaces h.intermediate \
        orientedReferenceFaces
          (combineCylAxisDefectFamily P 1 h.intermediate h.innerDefects h.innerSeparated) := by
      rw [← h.finalIsPatch]
      exact ⟨hH, hq.2⟩
    obtain ⟨g, hg, hremove⟩ := combineCylAxisDefectFamily_removed_face
      h.innerDefects h.innerSeparated q hr
    refine ⟨Sum.inr ⟨g, hg⟩, Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩⟩
    · exact cylAxisDefectRemovedFaces_subset g hremove
    · exact Or.inl ⟨rfl, hH, hq.1⟩
  · have hr : q ∈ orientedReferenceFaces φ \
        orientedReferenceFaces
          (combineCylAxisDefectFamily P 0 φ h.outerDefects h.outerSeparated) := by
      rw [← h.intermediateIsPatch]
      exact ⟨hq.1, hH⟩
    obtain ⟨a, ha, hremove⟩ := combineCylAxisDefectFamily_removed_face
      h.outerDefects h.outerSeparated q hr
    exact ⟨Sum.inl ⟨a, ha⟩, cylAxisDefectRemovedFaces_subset a hremove⟩

end
end TiltedIsing.Impl.Interface
end
