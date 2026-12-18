-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliarySelectedHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceLiftFirstIncidence
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths

/-! # Carried footprints of retained auxiliary defects

See the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. A retained inner defect sees the same
reference faces and retains every outer state that created one of them.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylLiftFirstInterfaceRestrictedIntermediate H F keep
local notation "GO" => cylLiftFirstInterfaceRetainedOuterDefects H F keep
local notation "GI" => cylLiftFirstInterfaceRetainedInnerDefects H F keep
local notation "Y" => auxiliaryLiftFirstRestrictedTwoStepHistory X keep hS

private theorem auxiliaryLiftFirstSelected_innerFootprint_eq
    (d : ↥GI) :
    cylLiftFirstFaces Pₛ 1 T d.val.support =
      cylLiftFirstHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩ := by
  have he := auxiliaryLiftFirstRestrictedInnerDefect_local X keep d
  have face (a : Square) (q : OrientedReferenceFace) :
      q ∈ cylLiftFirstComponentFaces Pₛ 1 T d.val.support a ↔
        q ∈ cylLiftFirstComponentFaces Pₛ 1 (H).intermediate d.val.support a := by
    have hs : nbhd2 (cylLiftedSupportComponent Pₛ 1 d.val.support a) ⊆
        nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support) :=
      nbhd2_mono_of_subset fun _ hr => hr.1
    constructor
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ (hs hq.2.1))
        (he _ (hs hq.2.2))).mp hq.1, hq.2⟩
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ (hs hq.2.1))
        (he _ (hs hq.2.2))).mpr hq.1, hq.2⟩
  ext q
  change (q ∈ ⋃ a ∈ cylAxisSupportLift Pₛ 1 d.val.support,
    cylLiftFirstComponentFaces Pₛ 1 T d.val.support a) ↔
    (q ∈ ⋃ a ∈ cylAxisSupportLift Pₛ 1 d.val.support,
      cylLiftFirstComponentFaces Pₛ 1 (H).intermediate d.val.support a)
  simp only [Set.mem_iUnion, face]

private theorem auxiliaryLiftFirstSelected_creator_mem
    (d : ↥GI) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩)
    (a : CylHistoryOuterDefect H) (ha : q ∈ cylAxisDefectAddedFaces a.val) :
    a.val ∈ GO := by
  have hn : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := fun hz => by
    have he := (auxiliaryHistory_inactiveDefects X).1 hz
    have hmem := a.2
    simp [he] at hmem
  have hSupp : (cylAxisSupportLift Pₛ 0 a.val.support).Nonempty := by
    obtain ⟨v, hv⟩ := (H).outerSupportsNonempty a.val a.2
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨z, by change QuotientAddGroup.mk z ∈ a.val.support; rwa [hz]⟩
  obtain ⟨z, hz⟩ := hSupp
  let h := fun z => charge (axisDefectSupport.axisFiber 0 (auxiliaryReference S) z)
  have hg := axisHeightGraph_of_antitone 0 (auxiliaryReference S) (auxiliaryReference_isMonotone S).1
    (auxiliaryReference_hasFiberEnds S 0 hn)
  let r := axisColumnDot 0 z (h z)
  have hzc : z ∈ nbhd2 (cylLiftedSupportComponent Pₛ 0 a.val.support z) :=
    mem_nbhd2_of_sqStarDist_le (a := z) ⟨hz, .refl⟩ (by simp [sqStarDist_eq_supDist])
  have hr : r ∈ cylLiftFirstHistoryOuterFootprint H a :=
    Set.mem_iUnion₂.mpr ⟨z, hz, axisColumnDot_mem 0 (auxiliaryReference S) h hg _ z hzc⟩
  let g : CylHistoryInnerDefect H := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  have hc : r ∈ cylLiftFirstHistoryFaceCarrier H q := Or.inr ⟨a, ha, hr⟩
  have hR : r ∈ cylLiftFirstHistoryCarriedFootprint H g := Set.mem_iUnion₂.mpr ⟨q, hq, hc⟩
  have hAdj : (cylLiftFirstHistoryOverlapGraph H).Adj (Sum.inl a) (Sum.inr g) :=
    ⟨by simp, r, hr, hR⟩
  have hSame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
  refine Finset.mem_filter.mpr ⟨a.2, a.2, ?_⟩
  unfold cylLiftFirstInterfaceLowerBaseObject
  rw [hSame]
  exact (Finset.mem_filter.mp d.2).2.2

/-- Every reference-face carrier used by a retained inner defect is the same
after restriction, including the contribution of its actual outer creators. -/
theorem auxiliaryLiftFirstSelected_innerCarrier_eq (d : ↥GI)
    (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩) :
    cylLiftFirstHistoryFaceCarrier Y q = cylLiftFirstHistoryFaceCarrier H q := by
  have he := auxiliaryLiftFirstRestrictedInnerDefect_local X keep d
  obtain ⟨z, _, hf⟩ := Set.mem_iUnion₂.mp hq
  have hs : nbhd2 (cylLiftedSupportComponent Pₛ 1 d.val.support z) ⊆
      nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support) :=
    nbhd2_mono_of_subset fun _ hr => hr.1
  have hFace := orientedReferenceFaces_mem_congr T (H).intermediate q
    (he _ (hs hf.2.1)) (he _ (hs hf.2.2))
  ext r
  constructor
  · rintro (hr | ⟨a, ha, har⟩)
    · exact Or.inl ⟨hr.1, hFace.mp hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.val, (Finset.mem_filter.mp a.2).1⟩, ha, har⟩
  · rintro (hr | ⟨a, ha, har⟩)
    · exact Or.inl ⟨hr.1, hFace.mpr hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.val, auxiliaryLiftFirstSelected_creator_mem X keep d q hq a ha⟩, ha, har⟩

/-- The carried footprint is unchanged for each rebased member of the actual
retained inner family. -/
theorem auxiliaryLiftFirstSelected_innerCarriedFootprint_eq
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0) (d : ↥GI)
    (hd : auxiliaryLiftFirstRestrictedInnerDefect X keep hS h d ∈ (Y).innerDefects) :
    cylLiftFirstHistoryCarriedFootprint Y ⟨_, hd⟩ =
      cylLiftFirstHistoryCarriedFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩ := by
  have hFoot : cylLiftFirstHistoryInnerFootprint Y ⟨_, hd⟩ =
      cylLiftFirstHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩ :=
    auxiliaryLiftFirstSelected_innerFootprint_eq X keep d
  ext r
  simp only [cylLiftFirstHistoryCarriedFootprint, hFoot, Set.mem_iUnion]
  apply exists_congr fun q => exists_congr fun hq => ?_
  rw [auxiliaryLiftFirstSelected_innerCarrier_eq X keep hS d q hq]

end
end TiltedIsing.Impl.Interface
