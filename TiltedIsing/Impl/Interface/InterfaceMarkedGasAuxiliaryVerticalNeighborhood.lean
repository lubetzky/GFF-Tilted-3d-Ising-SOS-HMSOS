-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestriction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Lower reference preservation around retained auxiliary vertical defects

See the proof of Lemma 3.24 [`lem:interface-components`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

section Cylinder

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- Deleting defect members that leave the tested spin unchanged preserves the patch there. -/
theorem combineCylAxisDefectSubfamily_eq_of_changesRetained
    {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (CylAxisDefect P i τ))
    (hF : CylAxisDefectFamilySeparated F) (hG : CylAxisDefectFamilySeparated G)
    (hGF : G ⊆ F) (c : Cube)
    (hkeep : ∀ d ∈ F, d.configuration c ≠ τ c → d ∈ G) :
    combineCylAxisDefectFamily P i τ G hG c =
      combineCylAxisDefectFamily P i τ F hF c := by
  by_cases hchange : combineCylAxisDefectFamily P i τ F hF c = τ c
  · rw [hchange]
    by_contra hne
    obtain ⟨d, hd, hdc⟩ := cyl_patch_changed_spin_member G hG c hne
    exact (cyl_patch_changed_spin_of_member F hF d (hGF hd) c hdc) hchange
  · obtain ⟨d, hd, hdc⟩ := cyl_patch_changed_spin_member F hF c hchange
    have hs := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hdc
    rw [combineCylAxisDefectFamily_eq_on_support G hG d (hkeep d hd hdc) c hs,
      combineCylAxisDefectFamily_eq_on_support F hF d hd c hs]

private theorem rebaseCylAxisDefectPatch_eq_of_reference_eq {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (c : Cube) (hc : τ' c = τ c) :
    rebaseCylAxisDefectPatch F hF τ' c =
      combineCylAxisDefectFamily P i τ F hF c := by
  unfold rebaseCylAxisDefectPatch
  split
  · rfl
  · rename_i hn
    rw [hc, combineCylAxisDefectFamily_eq_off_support F hF c]
    intro d hd hs
    exact hn ⟨d, hd, hs⟩

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
  (h : CylTwoStepHistory P φ hφ)
  (F : Finset (CylAxisDefect P 2 h.finalSurface))
  (hgφ : IsGraphConfiguration φ)
  (keep : (cylInterfaceBaseOverlapGraph h F).ConnectedComponent → Prop)

include hgφ in
private theorem cylInterfaceBaseGroup_lowerChange_mem (δ : ↥F)
    (z : Square) (hz : z ∈ nbhd2 (cylAxisSupportLift P 2 δ.val.support))
    (d : CylHistoryDefect h) (hd : cylHistoryDefectChangesColumn h z d) :
    cylInterfaceLowerBaseObject h F d ∈
      ((cylInterfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ)).supp := by
  have hq := cylHistoryAssignedFootprint_subset_component h d
    (cylHistoryDefectChangesColumn_face_mem h hgφ z d hd)
  have hδ : columnReferenceFace φ z ∈ cylInterfaceBaseAssignedFootprint h F (Sum.inr δ) :=
    ⟨columnReferenceFace_mem φ hgφ z, hz, by
      simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩
  apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
  apply SimpleGraph.ConnectedComponent.sound
  exact (show (cylInterfaceBaseOverlapGraph h F).Adj
    (cylInterfaceLowerBaseObject h F d) (Sum.inr δ) from
      ⟨Sum.inl_ne_inr, columnReferenceFace φ z, hq, hδ⟩).reachable

include hgφ in
/-- Whole-group restriction preserves both recomputed lower surfaces
on every neighborhood column of a retained third-stage state
(the proof of Lemma 3.24 [`lem:interface-components`]). This supplies the geometric reference equality used by independent deletion. -/
private theorem cylInterfaceRestrictedLower_neighborhood_eq (δ : ↥F)
    (hkeep : keep ((cylInterfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ))) :
    ∀ z ∈ nbhd2 (cylAxisSupportLift P 2 δ.val.support), ∀ k : ℤ,
      cylInterfaceRestrictedIntermediate h F keep (z.1, z.2, k) =
        h.intermediate (z.1, z.2, k) ∧
      cylInterfaceRestrictedOutput h F keep (z.1, z.2, k) =
        h.finalSurface (z.1, z.2, k) := by
  intro z hz k
  have hk (d : CylHistoryDefect h) (hd : cylHistoryDefectChangesColumn h z d) :
      keep ((cylInterfaceBaseOverlapGraph h F).connectedComponentMk
        (cylInterfaceLowerBaseObject h F d)) := by
    have hm := cylInterfaceBaseGroup_lowerChange_mem h F hgφ δ z hz d hd
    rw [(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hm]
    exact hkeep
  have ho : cylInterfaceRestrictedIntermediate h F keep (z.1, z.2, k) =
      h.intermediate (z.1, z.2, k) := by
    rw [h.intermediateIsPatch]
    apply combineCylAxisDefectSubfamily_eq_of_changesRetained
    · exact Finset.filter_subset _ _
    · intro a ha hchange
      exact Finset.mem_filter.mpr ⟨ha, ha, hk (Sum.inl ⟨a, ha⟩) ⟨k, hchange⟩⟩
  refine ⟨ho, ?_⟩
  unfold cylInterfaceRestrictedOutput
  rw [rebaseCylAxisDefectPatch_eq_of_reference_eq _ _ _ _ ho, h.finalIsPatch]
  apply combineCylAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.filter_subset _ _
  · intro g hg hchange
    exact Finset.mem_filter.mpr ⟨hg, hg, hk (Sum.inr ⟨g, hg⟩) ⟨k, hchange⟩⟩

include hgφ in
/-- The complete oriented dots and walls on a retained vertical
neighborhood are unchanged by lower-group restriction (the proof of Lemma 3.24 [`lem:interface-components`]).
The new configuration need not be postulated to be an SOS graph for
this literal equality of reference-face sets. -/
private theorem cylInterfaceRestrictedLower_referenceFootprint_eq (δ : ↥F)
    (hkeep : keep ((cylInterfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ))) :
    axisReferenceFootprint 2 (cylInterfaceRestrictedOutput h F keep)
        (nbhd2 (cylAxisSupportLift P 2 δ.val.support)) =
      axisReferenceFootprint 2 h.finalSurface
        (nbhd2 (cylAxisSupportLift P 2 δ.val.support)) := by
  have he (c : Cube) (hc : axisPlanePoint 2 c ∈
      nbhd2 (cylAxisSupportLift P 2 δ.val.support)) :
      cylInterfaceRestrictedOutput h F keep c = h.finalSurface c := by
    rcases c with ⟨x, y, k⟩
    exact (cylInterfaceRestrictedLower_neighborhood_eq h F hgφ keep δ hkeep (x, y) hc k).2
  ext q
  constructor
  · intro hq
    exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ hq.2.1)
      (he _ hq.2.2)).mp hq.1, hq.2⟩
  · intro hq
    exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ hq.2.1)
      (he _ hq.2.2)).mpr hq.1, hq.2⟩

end Cylinder

private theorem auxiliaryReference_isGraph (S : InterfaceMatchingSector)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    IsGraphConfiguration (auxiliaryReference S) :=
  graphConfiguration_of_verticalAntitone _
    (auxiliaryReference_hasFiberEnds S 2 hS.ne')
    (auxiliaryReference_isMonotone S).2.2

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (δ : ↥X.history.verticalDefects)
  (hkeep : keep ((cylInterfaceBaseOverlapGraph X.history.lower
    X.history.verticalDefects).connectedComponentMk (Sum.inr δ)))

include hS hkeep in
/-- Whole-component deletion preserves the two lower configurations on every column
in the two-square neighborhood of a retained vertical defect of an active auxiliary history. -/
theorem auxiliaryRestrictedLower_neighborhood_eq :
    ∀ z ∈ nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 δ.val.support), ∀ k : ℤ,
      cylInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep
          (z.1, z.2, k) = X.history.lower.intermediate (z.1, z.2, k) ∧
      cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep
          (z.1, z.2, k) = X.history.lower.finalSurface (z.1, z.2, k) :=
  cylInterfaceRestrictedLower_neighborhood_eq X.history.lower X.history.verticalDefects
    (auxiliaryReference_isGraph S hS) keep δ hkeep

include hS hkeep in
/-- The same restriction preserves the literal oriented reference footprint of the retained
vertical defect on the recomputed lower output. -/
theorem auxiliaryRestrictedLower_referenceFootprint_eq :
    axisReferenceFootprint 2
        (cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep)
        (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 δ.val.support)) =
      axisReferenceFootprint 2 X.history.lower.finalSurface
        (nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 δ.val.support)) :=
  cylInterfaceRestrictedLower_referenceFootprint_eq X.history.lower X.history.verticalDefects
    (auxiliaryReference_isGraph S hS) keep δ hkeep

end
end TiltedIsing.Impl.Interface
