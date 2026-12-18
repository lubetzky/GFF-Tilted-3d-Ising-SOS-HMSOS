-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRestriction
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryColumnOwner
import TiltedIsing.Impl.Interface.InterfaceLiftFirstIncidence
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # Lower reference preservation around retained lift-first vertical defects

See the proof of Lemma 3.24 [`lem:interface-components`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

section Cylinder

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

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
  (keep : (cylLiftFirstInterfaceBaseOverlapGraph h F).ConnectedComponent → Prop)

include hgφ in
private theorem cylLiftFirstInterfaceBaseGroup_lowerChange_mem (δ : ↥F)
    (z : Square) (hz : z ∈ nbhd2 (cylAxisSupportLift P 2 δ.val.support))
    (d : CylHistoryDefect h) (hd : cylHistoryDefectChangesColumn h z d) :
    cylLiftFirstInterfaceLowerBaseObject h F d ∈
      ((cylLiftFirstInterfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ)).supp := by
  have hq : columnReferenceFace φ z ∈
      cylLiftFirstHistoryFootprint h ((cylLiftFirstHistoryOverlapGraph h).connectedComponentMk d) :=
    Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
      cylLiftFirstHistoryDefectChangesColumn_face_mem h hgφ z d hd⟩
  have hδ : columnReferenceFace φ z ∈ cylLiftFirstInterfaceBaseAssignedFootprint h F (Sum.inr δ) :=
    (cylLiftFirst_dot_mem_iff P 2 φ δ.val.support _ true).mpr
      ⟨columnReferenceFace_mem φ hgφ z, hz, by
        simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩
  apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
  apply SimpleGraph.ConnectedComponent.sound
  exact (show (cylLiftFirstInterfaceBaseOverlapGraph h F).Adj
    (cylLiftFirstInterfaceLowerBaseObject h F d) (Sum.inr δ) from
      ⟨Sum.inl_ne_inr, columnReferenceFace φ z, hq, hδ⟩).reachable

include hgφ in
/-- Whole-group restriction preserves both recomputed lower surfaces
on every neighborhood column of a retained third-stage state
(the proof of Lemma 3.24 [`lem:interface-components`]). This supplies the geometric reference equality used by independent deletion. -/
private theorem cylLiftFirstInterfaceRestrictedLower_neighborhood_eq (δ : ↥F)
    (hkeep : keep ((cylLiftFirstInterfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ))) :
    ∀ z ∈ nbhd2 (cylAxisSupportLift P 2 δ.val.support), ∀ k : ℤ,
      cylLiftFirstInterfaceRestrictedIntermediate h F keep (z.1, z.2, k) =
        h.intermediate (z.1, z.2, k) ∧
      cylLiftFirstInterfaceRestrictedOutput h F keep (z.1, z.2, k) =
        h.finalSurface (z.1, z.2, k) := by
  intro z hz k
  have hk (d : CylHistoryDefect h) (hd : cylHistoryDefectChangesColumn h z d) :
      keep ((cylLiftFirstInterfaceBaseOverlapGraph h F).connectedComponentMk
        (cylLiftFirstInterfaceLowerBaseObject h F d)) := by
    have hm := cylLiftFirstInterfaceBaseGroup_lowerChange_mem h F hgφ δ z hz d hd
    rw [(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hm]
    exact hkeep
  have ho : cylLiftFirstInterfaceRestrictedIntermediate h F keep (z.1, z.2, k) =
      h.intermediate (z.1, z.2, k) := by
    rw [h.intermediateIsPatch]
    apply combineCylAxisDefectSubfamily_eq_of_changesRetained
    · exact Finset.filter_subset _ _
    · intro a ha hchange
      exact Finset.mem_filter.mpr ⟨ha, ha, hk (Sum.inl ⟨a, ha⟩) ⟨k, hchange⟩⟩
  refine ⟨ho, ?_⟩
  unfold cylLiftFirstInterfaceRestrictedOutput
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
private theorem cylLiftFirstInterfaceRestrictedLower_referenceFootprint_eq (δ : ↥F)
    (hkeep : keep ((cylLiftFirstInterfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ))) :
    cylLiftFirstFaces P 2 (cylLiftFirstInterfaceRestrictedOutput h F keep) δ.val.support =
      cylLiftFirstFaces P 2 h.finalSurface δ.val.support := by
  have he (c : Cube) (hc : axisPlanePoint 2 c ∈
      nbhd2 (cylAxisSupportLift P 2 δ.val.support)) :
      cylLiftFirstInterfaceRestrictedOutput h F keep c = h.finalSurface c := by
    rcases c with ⟨x, y, k⟩
    exact (cylLiftFirstInterfaceRestrictedLower_neighborhood_eq h F hgφ keep δ hkeep (x, y) hc k).2
  have localFace (a : Square) (q : OrientedReferenceFace) :
      q ∈ cylLiftFirstComponentFaces P 2 (cylLiftFirstInterfaceRestrictedOutput h F keep)
        δ.val.support a ↔ q ∈ cylLiftFirstComponentFaces P 2 h.finalSurface δ.val.support a := by
    have hsub : nbhd2 (cylLiftedSupportComponent P 2 δ.val.support a) ⊆
        nbhd2 (cylAxisSupportLift P 2 δ.val.support) :=
      nbhd2_mono_of_subset fun _ hx => hx.1
    constructor
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ (hsub hq.2.1))
        (he _ (hsub hq.2.2))).mp hq.1, hq.2⟩
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ (hsub hq.2.1))
        (he _ (hsub hq.2.2))).mpr hq.1, hq.2⟩
  ext q
  exact ⟨fun hq => by
      obtain ⟨a, ha, hq⟩ := Set.mem_iUnion₂.mp hq
      exact Set.mem_iUnion₂.mpr ⟨a, ha, (localFace a q).mp hq⟩,
    fun hq => by
      obtain ⟨a, ha, hq⟩ := Set.mem_iUnion₂.mp hq
      exact Set.mem_iUnion₂.mpr ⟨a, ha, (localFace a q).mpr hq⟩⟩

end Cylinder

private theorem auxiliaryReference_isGraph (S : InterfaceMatchingSector)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    IsGraphConfiguration (auxiliaryReference S) :=
  graphConfiguration_of_verticalAntitone _
    (auxiliaryReference_hasFiberEnds S 2 hS.ne')
    (auxiliaryReference_isMonotone S).2.2

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (δ : ↥X.history.verticalDefects)
  (hkeep : keep ((cylLiftFirstInterfaceBaseOverlapGraph X.history.lower
    X.history.verticalDefects).connectedComponentMk (Sum.inr δ)))

include hS hkeep in
/-- Whole-component deletion preserves the two lower configurations on every column
in the two-square neighborhood of a retained vertical defect of an active auxiliary history. -/
theorem auxiliaryLiftFirstRestrictedLower_neighborhood_eq :
    ∀ z ∈ nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 2 δ.val.support), ∀ k : ℤ,
      cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep
          (z.1, z.2, k) = X.history.lower.intermediate (z.1, z.2, k) ∧
      cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep
          (z.1, z.2, k) = X.history.lower.finalSurface (z.1, z.2, k) :=
  cylLiftFirstInterfaceRestrictedLower_neighborhood_eq X.history.lower X.history.verticalDefects
    (auxiliaryReference_isGraph S hS) keep δ hkeep

include hS hkeep in
/-- The same restriction preserves the literal oriented reference footprint of the retained
vertical defect on the recomputed lower output. -/
theorem auxiliaryLiftFirstRestrictedLower_referenceFootprint_eq :
    cylLiftFirstFaces (auxiliaryPeriodMap S) 2
        (cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep) δ.val.support =
      cylLiftFirstFaces (auxiliaryPeriodMap S) 2 X.history.lower.finalSurface δ.val.support :=
  cylLiftFirstInterfaceRestrictedLower_referenceFootprint_eq X.history.lower X.history.verticalDefects
    (auxiliaryReference_isGraph S hS) keep δ hkeep

end
end TiltedIsing.Impl.Interface
