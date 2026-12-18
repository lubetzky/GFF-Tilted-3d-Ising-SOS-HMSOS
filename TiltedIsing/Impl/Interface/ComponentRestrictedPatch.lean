-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ComponentColumnPreservation

/-! # Restricting lower patches to whole base groups

See the proof of Lemma 3.24 [`lem:interface-components`]. These are raw patch identities. They supply the local
reference-preservation input to independent deletion; admissibility and
the transported defect structures remain separate obligations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Apply existing separated states on their supports and use a new
reference elsewhere (the proof of Lemma 3.24 [`lem:interface-components`]). This defines the raw recomputed
patch on every cube; it does not assert admissibility of the result. -/
def rebaseAxisDefectPatch {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (c : Cube) : Bool :=
  if ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support then
    combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c else τ' c

/-- A raw rebased patch agrees with the original patch at every cube
where its old and new reference agree. -/
theorem rebaseAxisDefectPatch_eq_of_reference_eq {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (c : Cube) (hc : τ' c = τ c) :
    rebaseAxisDefectPatch F hF τ' c =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c := by
  unfold rebaseAxisDefectPatch
  split
  · rfl
  · rename_i hn
    rw [hc, combineAxisDefectFamily_eq_off_support F hF c]
    intro d hd hs
    exact hn ⟨d, hd, hs⟩

variable (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
  (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
  (keep : (interfaceBaseOverlapGraph h F).ConnectedComponent → Prop)

/-- Retain exactly the outer states whose base group is selected
(the proof of Lemma 3.24 [`lem:interface-components`]). No ordering or duplicated defect is introduced. -/
def interfaceRetainedOuterDefects :=
  h.outerDefects.filter (fun a => ∃ ha : a ∈ h.outerDefects,
    keep ((interfaceBaseOverlapGraph h F).connectedComponentMk
      (interfaceLowerBaseObject h F (Sum.inl ⟨a, ha⟩))))

/-- Retain exactly the inner states whose base group is selected,
keeping their original state data and support (the proof of Lemma 3.24 [`lem:interface-components`]). -/
def interfaceRetainedInnerDefects :=
  h.innerDefects.filter (fun g => ∃ hg : g ∈ h.innerDefects,
    keep ((interfaceBaseOverlapGraph h F).connectedComponentMk
      (interfaceLowerBaseObject h F (Sum.inr ⟨g, hg⟩))))

theorem interfaceRetainedOuterDefects_separated :
    AxisDefectFamilySeparated (interfaceRetainedOuterDefects h F keep) := by
  intro d hd e he hne
  exact h.outerSeparated d (Finset.mem_filter.mp hd).1
    e (Finset.mem_filter.mp he).1 hne

theorem interfaceRetainedInnerDefects_separated :
    AxisDefectFamilySeparated (interfaceRetainedInnerDefects h F keep) := by
  intro d hd e he hne
  exact h.innerSeparated d (Finset.mem_filter.mp hd).1
    e (Finset.mem_filter.mp he).1 hne

/-- The intermediate configuration recomputed from the retained outer
states, the proof of Lemma 3.24 [`lem:interface-components`]. -/
def interfaceRestrictedIntermediate : Cube → Bool :=
  combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 (interfaceRetainedOuterDefects h F keep)
    (interfaceRetainedOuterDefects_separated h F keep)

/-- The output recomputed from retained inner states over the new
intermediate configuration, the proof of Lemma 3.24 [`lem:interface-components`]. -/
def interfaceRestrictedOutput : Cube → Bool :=
  rebaseAxisDefectPatch (interfaceRetainedInnerDefects h F keep)
    (interfaceRetainedInnerDefects_separated h F keep)
    (interfaceRestrictedIntermediate h F keep)

/-- Whole-group restriction preserves both recomputed lower surfaces
on every neighborhood column of a retained third-stage state
(the proof of Lemma 3.24 [`lem:interface-components`]). This is a geometric clause of independent deletion,
not its full admissibility and excess-preservation assertion. -/
theorem interfaceRestrictedLower_neighborhood_eq (δ : ↥F)
    (hkeep : keep ((interfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ))) :
    ∀ z ∈ nbhd2 (axisSupportLift 2 δ.val.support), ∀ k : ℤ,
      interfaceRestrictedIntermediate h F keep (z.1, z.2, k) =
        h.intermediate (z.1, z.2, k) ∧
      interfaceRestrictedOutput h F keep (z.1, z.2, k) =
        h.finalSurface (z.1, z.2, k) := by
  intro z hz k
  have hk (d : HistoryDefect h) (hd : historyDefectChangesColumn h z d) :
      keep ((interfaceBaseOverlapGraph h F).connectedComponentMk
        (interfaceLowerBaseObject h F d)) := by
    have hm := interfaceBaseGroup_lowerChange_mem h F δ z hz d hd
    rw [(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hm]
    exact hkeep
  have ho : interfaceRestrictedIntermediate h F keep (z.1, z.2, k) =
      h.intermediate (z.1, z.2, k) := by
    rw [h.intermediateIsPatch]
    apply combineAxisDefectSubfamily_eq_of_changesRetained
    · exact Finset.filter_subset _ _
    · intro a ha hchange
      exact Finset.mem_filter.mpr ⟨ha, ha, hk (Sum.inl ⟨a, ha⟩) ⟨k, hchange⟩⟩
  refine ⟨ho, ?_⟩
  unfold interfaceRestrictedOutput
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ ho, h.finalIsPatch]
  apply combineAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.filter_subset _ _
  · intro g hg hchange
    exact Finset.mem_filter.mpr ⟨hg, hg, hk (Sum.inr ⟨g, hg⟩) ⟨k, hchange⟩⟩

/-- The complete oriented dots and walls on a retained vertical
neighborhood are unchanged by lower-group restriction (the proof of Lemma 3.24 [`lem:interface-components`]).
The new configuration need not be postulated to be an SOS graph for
this literal equality of reference-face sets. -/
theorem interfaceRestrictedLower_referenceFootprint_eq (δ : ↥F)
    (hkeep : keep ((interfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ))) :
    axisReferenceFootprint 2 (interfaceRestrictedOutput h F keep)
        (nbhd2 (axisSupportLift 2 δ.val.support)) =
      axisReferenceFootprint 2 h.finalSurface
        (nbhd2 (axisSupportLift 2 δ.val.support)) := by
  have he (c : Cube) (hc : axisPlanePoint 2 c ∈
      nbhd2 (axisSupportLift 2 δ.val.support)) :
      interfaceRestrictedOutput h F keep c = h.finalSurface c := by
    rcases c with ⟨x, y, k⟩
    exact (interfaceRestrictedLower_neighborhood_eq h F keep δ hkeep (x, y) hc k).2
  ext q
  constructor
  · intro hq
    exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ hq.2.1)
      (he _ hq.2.2)).mp hq.1, hq.2⟩
  · intro hq
    exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ hq.2.1)
      (he _ hq.2.2)).mpr hq.1, hq.2⟩

end
end TiltedIsing.Impl.Interface
