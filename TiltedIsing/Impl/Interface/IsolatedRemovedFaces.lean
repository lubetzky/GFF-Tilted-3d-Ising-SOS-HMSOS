-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedStageEnergy

/-! # Removed reference faces of isolated reconstructions

See the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. At each stage a removed reference face is assigned
to a retained state. Common intermediate faces have singleton carriers;
third-stage faces are read on the original physical columns. All
reference-transport conditions are discharged for whole base groups.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- A removed face of a rebased patch was removed by an actual retained
state, if the reference is unchanged on its neighborhood. -/
theorem rebaseAxisDefectPatch_removed_face_of_reference_eq {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : Cube → Bool)
    (href : ∀ d ∈ F, ∀ c : Cube,
      axisPlanePoint i c ∈ nbhd2 (axisSupportLift i d.support) → τ' c = τ c)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces τ' \
      orientedReferenceFaces (rebaseAxisDefectPatch F hF τ')) :
    ∃ d ∈ F, q ∈ axisDefectRemovedFaces d := by
  have ht : ∃ d ∈ F,
      axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support ∨
        axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ axisSupportLift i d.support := by
    by_contra hn
    have ha : ¬ ∃ d ∈ F, axisPlanePoint i q.1.1 ∈ axisSupportLift i d.support := by
      rintro ⟨d, hd, hc⟩; exact hn ⟨d, hd, Or.inl hc⟩
    have hb : ¬ ∃ d ∈ F, axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈
        axisSupportLift i d.support := by
      rintro ⟨d, hd, hc⟩; exact hn ⟨d, hd, Or.inr hc⟩
    apply hq.2
    apply (orientedReferenceFaces_mem_congr _ τ' q ?_ ?_).mpr hq.1
    · simp only [rebaseAxisDefectPatch, if_neg ha]
    · simp only [rebaseAxisDefectPatch, if_neg hb]
  obtain ⟨d, hd, ht⟩ := ht
  have hn := axisBondColumns_mem_nbhd2 i (axisSupportLift i d.support) q.1 ht
  have hr₀ := href d hd _ hn.1
  have hr₁ := href d hd _ hn.2
  have he₀ := rebaseAxisDefectPatch_eq_of_others_absent F hF τ' d hd q.1.1
    (fun e he hne => (separated_defects_avoid_incident_face F hF d e hd he hne.symm q.1 ht).1) hr₀
  have he₁ := rebaseAxisDefectPatch_eq_of_others_absent F hF τ' d hd _
    (fun e he hne => (separated_defects_avoid_incident_face F hF d e hd he hne.symm q.1 ht).2) hr₁
  exact ⟨d, hd, (orientedReferenceFaces_mem_congr τ' τ q hr₀ hr₁).mp hq.1,
    fun h => hq.2 ((orientedReferenceFaces_mem_congr _ _ q he₀ he₁).mpr h)⟩

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- A retained lower state's entire assigned footprint lies in the
selected base component's old footprint. -/
theorem interfaceLowerAssignedFootprint_subset_base
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (d : HistoryDefect X.lower)
    (hd : (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects d) = C) :
    historyAssignedFootprint X.lower d ⊆
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
  intro q hq
  exact Set.mem_iUnion₂.mpr ⟨interfaceLowerBaseObject X.lower X.verticalDefects d,
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hd,
    historyAssignedFootprint_subset_component X.lower d hq⟩

/-- Removed reference faces at all three raw isolated stages belong to
the old footprint of that component (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceIsolatedComponent_removedFaces
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let keep := fun D => D = C
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    (orientedReferenceFaces φ.1 \
      orientedReferenceFaces (interfaceRestrictedIntermediate X.lower X.verticalDefects keep) ⊆ P) ∧
    (orientedReferenceFaces φ.1 \
      orientedReferenceFaces (interfaceRestrictedOutput X.lower X.verticalDefects keep) ⊆ P) ∧
    (orientedReferenceFaces φ.1 \
      orientedReferenceFaces (interfaceRestrictedInterface X keep) ⊆ P) := by
  let keep := fun D => D = C
  let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
  have hH : orientedReferenceFaces φ.1 \
      orientedReferenceFaces (interfaceRestrictedIntermediate X.lower X.verticalDefects keep) ⊆ P := by
    intro q hq
    obtain ⟨a, ha, hqa⟩ := combineAxisDefectFamily_removed_face
      (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
      (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) q hq
    obtain ⟨ha, ha', hkeep⟩ := Finset.mem_filter.mp ha
    exact interfaceLowerAssignedFootprint_subset_base X C (Sum.inl ⟨a, ha⟩) hkeep
      (axisDefectRemovedFaces_subset a hqa)
  have hS : orientedReferenceFaces φ.1 \
      orientedReferenceFaces (interfaceRestrictedOutput X.lower X.verticalDefects keep) ⊆ P := by
    intro q hq
    by_cases hHq : q ∈ orientedReferenceFaces
        (interfaceRestrictedIntermediate X.lower X.verticalDefects keep)
    · obtain ⟨g, hg, hqg⟩ := rebaseAxisDefectPatch_removed_face_of_reference_eq
        (interfaceRetainedInnerDefects X.lower X.verticalDefects keep)
        (interfaceRetainedInnerDefects_separated X.lower X.verticalDefects keep) _ (by
          intro g hg c hc
          obtain ⟨hg, hg', hkeep⟩ := Finset.mem_filter.mp hg
          exact interfaceRestrictedIntermediate_innerNeighborhood_eq X.lower X.verticalDefects keep
            ⟨g, hg⟩ hkeep c hc) q ⟨hHq, hq.2⟩
      obtain ⟨hg, hg', hkeep⟩ := Finset.mem_filter.mp hg
      apply interfaceLowerAssignedFootprint_subset_base X C (Sum.inr ⟨g, hg⟩) hkeep
      exact Set.mem_iUnion₂.mpr ⟨q, axisDefectRemovedFaces_subset g hqg,
        Or.inl ⟨rfl, hqg.1, hq.1⟩⟩
    · exact hH ⟨hq.1, hHq⟩
  refine ⟨hH, hS, ?_⟩
  intro q hq
  by_cases hSq : q ∈ orientedReferenceFaces
      (interfaceRestrictedOutput X.lower X.verticalDefects keep)
  · obtain ⟨d, hd, hqd⟩ := rebaseAxisDefectPatch_removed_face_of_reference_eq
      (interfaceRetainedVerticalDefects X keep)
      (interfaceRetainedVerticalDefects_separated X keep) _ (by
        intro d hd c hc
        obtain ⟨hd, hd', hkeep⟩ := Finset.mem_filter.mp hd
        rcases c with ⟨x,y,z⟩
        exact (interfaceRestrictedLower_neighborhood_eq X.lower X.verticalDefects keep
          ⟨d, hd⟩ hkeep (x,y) hc z).2) q ⟨hSq, hq.2⟩
    obtain ⟨hd, hd', hkeep⟩ := Finset.mem_filter.mp hd
    have hn := axisBondColumns_mem_nbhd2 2 (axisSupportLift 2 d.support) q.1
      (axisDefect_changedFace_incident d q (Or.inr hqd))
    exact Set.mem_iUnion₂.mpr ⟨Sum.inr ⟨d, hd⟩,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hkeep, hq.1, hn⟩
  · exact hS ⟨hq.1, hSq⟩

end
end TiltedIsing.Impl.Interface
