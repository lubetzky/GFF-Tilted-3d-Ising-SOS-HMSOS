-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySelectedHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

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
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylInterfaceRestrictedIntermediate H F keep
local notation "GO" => cylInterfaceRetainedOuterDefects H F keep
local notation "GI" => cylInterfaceRetainedInnerDefects H F keep
local notation "Y" => auxiliaryRestrictedTwoStepHistory X keep hS

private theorem auxiliarySelected_innerFootprint_eq
    (d : ↥GI) :
    axisReferenceFootprint 1 T (nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) =
      cylHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩ := by
  ext q
  have he := auxiliaryRestrictedInnerDefect_local X keep d
  constructor
  · intro hq
    exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ hq.2.1)
      (he _ hq.2.2)).mp hq.1, hq.2⟩
  · intro hq
    exact ⟨(orientedReferenceFaces_mem_congr _ _ q (he _ hq.2.1)
      (he _ hq.2.2)).mpr hq.1, hq.2⟩

private theorem auxiliarySelected_creator_mem
    (d : ↥GI) (q : OrientedReferenceFace)
    (hq : q ∈ cylHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩)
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
  obtain ⟨r, hr⟩ := axisReferenceFootprint_nonempty 0 (auxiliaryReference S)
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0)
    (auxiliaryReference_hasFiberEnds S 0 hn)
    (cylAxisSupportLift Pₛ 0 a.val.support) hSupp
  let g : CylHistoryInnerDefect H := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  have hc : r ∈ cylHistoryFaceCarrier H q := Or.inr ⟨a, ha, hr⟩
  have hR : r ∈ cylHistoryCarriedFootprint H g := Set.mem_iUnion₂.mpr ⟨q, hq, hc⟩
  have hAdj : (cylHistoryOverlapGraph H).Adj (Sum.inl a) (Sum.inr g) :=
    ⟨by simp, r, hr, hR⟩
  have hSame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hAdj
  refine Finset.mem_filter.mpr ⟨a.2, a.2, ?_⟩
  unfold cylInterfaceLowerBaseObject
  rw [hSame]
  exact (Finset.mem_filter.mp d.2).2.2

/-- Every reference-face carrier used by a retained inner defect is the same
after restriction, including the contribution of its actual outer creators. -/
theorem auxiliarySelected_innerCarrier_eq (d : ↥GI)
    (q : OrientedReferenceFace)
    (hq : q ∈ cylHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩) :
    cylHistoryFaceCarrier Y q = cylHistoryFaceCarrier H q := by
  have he := auxiliaryRestrictedInnerDefect_local X keep d
  have hFace := orientedReferenceFaces_mem_congr T (H).intermediate q (he _ hq.2.1) (he _ hq.2.2)
  ext r
  constructor
  · rintro (hr | ⟨a, ha, har⟩)
    · exact Or.inl ⟨hr.1, hFace.mp hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.val, (Finset.mem_filter.mp a.2).1⟩, ha, har⟩
  · rintro (hr | ⟨a, ha, har⟩)
    · exact Or.inl ⟨hr.1, hFace.mpr hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.val, auxiliarySelected_creator_mem X keep d q hq a ha⟩, ha, har⟩

/-- The carried footprint is unchanged for each rebased member of the actual
retained inner family. -/
theorem auxiliarySelected_innerCarriedFootprint_eq
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0) (d : ↥GI)
    (hd : auxiliaryRestrictedInnerDefect X keep hS h d ∈ (Y).innerDefects) :
    cylHistoryCarriedFootprint Y ⟨_, hd⟩ =
      cylHistoryCarriedFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩ := by
  have hFoot : cylHistoryInnerFootprint Y ⟨_, hd⟩ =
      cylHistoryInnerFootprint H ⟨d.val, (Finset.mem_filter.mp d.2).1⟩ :=
    auxiliarySelected_innerFootprint_eq X keep d
  ext r
  simp only [cylHistoryCarriedFootprint, hFoot, Set.mem_iUnion]
  apply exists_congr fun q => exists_congr fun hq => ?_
  rw [auxiliarySelected_innerCarrier_eq X keep hS d q hq]

end
end TiltedIsing.Impl.Interface
