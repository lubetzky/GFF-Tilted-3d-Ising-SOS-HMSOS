-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRetainedFootprint
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalized
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionIndex
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNestedRestriction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryBlocks
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryRestriction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive

/-! # Isolation and index readback of revised auxiliary blocks

The induced lower, base, and expanded graphs retain their literal lift-first
footprints on the matching cylinder (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

section LowerIndex

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Y" => auxiliaryLiftFirstRestrictedHistory X keep hS
local notation "LX" => X.history.lower
local notation "FX" => X.history.verticalDefects
local notation "GO" => cylLiftFirstInterfaceRetainedOuterDefects LX FX keep
local notation "GI" => cylLiftFirstInterfaceRetainedInnerDefects LX FX keep
local notation "GV" => cylLiftFirstInterfaceRetainedVerticalDefects X.history keep
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- A lower component is retained when its base overlap component is selected. -/
def auxiliaryLiftFirstRetainLowerComponent (C : (cylLiftFirstHistoryOverlapGraph LX).ConnectedComponent) : Prop :=
  keep ((cylLiftFirstInterfaceBaseOverlapGraph LX FX).connectedComponentMk (.inl C))

local notation "keepLower" => auxiliaryLiftFirstRetainLowerComponent X keep

/-- Restriction retains exactly the selected outer defects with their original indices. -/
def auxiliaryLiftFirstRestrictedOuterIndexEquiv :
    ↥GO ≃ {d : CylHistoryOuterDefect LX // keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk (.inl d))} := by
  unfold cylLiftFirstInterfaceRetainedOuterDefects
  refine finsetFilterSubtypeEquiv _ _ _ (fun d => ?_)
  simp [auxiliaryLiftFirstRetainLowerComponent, cylLiftFirstInterfaceLowerBaseObject, d.2]

/-- The original indices of the selected inner defects. -/
def auxiliaryLiftFirstSelectedInnerIndexEquiv :
    ↥GI ≃ {d : CylHistoryInnerDefect LX // keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk (.inr d))} := by
  unfold cylLiftFirstInterfaceRetainedInnerDefects
  refine finsetFilterSubtypeEquiv _ _ _ (fun d => ?_)
  simp [auxiliaryLiftFirstRetainLowerComponent, cylLiftFirstInterfaceLowerBaseObject, d.2]

/-- The original indices of the selected vertical defects. -/
def auxiliaryLiftFirstSelectedVerticalIndexEquiv :
    ↥GV ≃ {d : ↥FX // keep ((cylLiftFirstInterfaceBaseOverlapGraph LX FX).connectedComponentMk (.inr d))} := by
  unfold cylLiftFirstInterfaceRetainedVerticalDefects
  refine finsetFilterSubtypeEquiv _ _ _ (fun d => ?_)
  simp [d.2]

/-- The rebase of all selected inner defects maps bijectively onto the restricted inner family. -/
def auxiliaryLiftFirstRestrictedInnerRebaseEquiv (hn : N₁ ≠ 0) :
    ↥GI ≃ ↥(cylRebasedFamily GI (auxiliaryLiftFirstRestrictedInnerDefect X keep hS hn)) :=
  cylRebasedFamilyEquiv (cylLiftFirstInterfaceRetainedInnerDefects_separated LX FX keep)
    (fun d => (LX).innerSupportsNonempty d.val (Finset.mem_filter.mp d.2).1) _ (fun _ => rfl)

/-- The rebase of all selected vertical defects maps bijectively onto the restricted vertical family. -/
def auxiliaryLiftFirstRestrictedVerticalRebaseEquiv :
    ↥GV ≃ ↥(Y).history.verticalDefects :=
  cylRebasedFamilyEquiv (cylLiftFirstInterfaceRetainedVerticalDefects_separated X.history keep)
    (fun d => X.history.verticalNonempty d.val (Finset.mem_filter.mp d.2).1) _ (fun _ => rfl)

/-- A restricted inner defect has the index of exactly one original retained inner defect. -/
def auxiliaryLiftFirstRestrictedInnerIndexEquiv :
    CylHistoryInnerDefect (Y).history.lower ≃
      {d : CylHistoryInnerDefect LX // keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk (.inr d))} := by
  by_cases hn : N₁ ≠ 0
  · exact (Equiv.subtypeEquivRight (fun d => by
      change d ∈ auxiliaryLiftFirstRestrictedInnerFamily X keep hS ↔ _
      rw [auxiliaryLiftFirstRestrictedInnerFamily, dite_eq_left hn]
      exact Iff.rfl)).trans
        ((auxiliaryLiftFirstRestrictedInnerRebaseEquiv X keep hS hn).symm.trans (auxiliaryLiftFirstSelectedInnerIndexEquiv X keep))
  · have hEmpty : (Y).history.lower.innerDefects = ∅ := dite_eq_right hn
    haveI : IsEmpty (CylHistoryInnerDefect (Y).history.lower) :=
      ⟨fun d => Finset.notMem_empty d.val (hEmpty ▸ d.2)⟩
    haveI : IsEmpty {d : CylHistoryInnerDefect LX //
        keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk (.inr d))} :=
      ⟨fun d => by
        have he := (auxiliaryHistory_inactiveDefects X).2 (not_ne_iff.mp hn)
        exact Finset.notMem_empty d.val.val (he ▸ d.val.2)⟩
    exact Equiv.equivOfIsEmpty _ _

/-- The restricted lower defect carrier is the induced lower graph's vertex carrier. -/
def auxiliaryLiftFirstRestrictedLowerIndexEquiv :
    CylHistoryDefect (Y).history.lower ≃
      {d : CylHistoryDefect LX // keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk d)} :=
  (Equiv.sumCongr (auxiliaryLiftFirstRestrictedOuterIndexEquiv X keep)
    (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS)).trans
      (Equiv.subtypeSum (p := fun d => keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk d))).symm

/-- The indexed restricted inner defect corresponding to an original kept state has the
same carried footprint, including the faces inherited from outer states. -/
theorem auxiliaryLiftFirstRestrictedInnerIndex_carriedFootprint
    (d : CylHistoryInnerDefect (Y).history.lower) :
    cylLiftFirstHistoryCarriedFootprint (Y).history.lower d =
      cylLiftFirstHistoryCarriedFootprint LX (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS d).val := by
  have hn : N₁ ≠ 0 := by
    intro hz
    have he : (Y).history.lower.innerDefects = ∅ := dite_eq_right (not_ne_iff.mpr hz)
    exact Finset.notMem_empty d.val (he ▸ d.2)
  have hd := d.2
  change d.val ∈ auxiliaryLiftFirstRestrictedInnerFamily X keep hS at hd
  rw [auxiliaryLiftFirstRestrictedInnerFamily, dite_eq_left hn] at hd
  let a := (auxiliaryLiftFirstRestrictedInnerRebaseEquiv X keep hS hn).symm ⟨d.val, hd⟩
  have ha := congrArg Subtype.val ((auxiliaryLiftFirstRestrictedInnerRebaseEquiv X keep hS hn).apply_symm_apply
    (⟨d.val, hd⟩ : ↥(cylRebasedFamily GI (auxiliaryLiftFirstRestrictedInnerDefect X keep hS hn))))
  change auxiliaryLiftFirstRestrictedInnerDefect X keep hS hn a = d.val at ha
  have hm : auxiliaryLiftFirstRestrictedInnerDefect X keep hS hn a ∈ (Y).history.lower.innerDefects :=
    ha.symm ▸ d.2
  have hindex : (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS d).val =
      ⟨a.val, (Finset.mem_filter.mp a.2).1⟩ := by
    unfold auxiliaryLiftFirstRestrictedInnerIndexEquiv
    rw [dite_eq_left hn]
    rfl
  rw [hindex, ← auxiliaryLiftFirstSelected_innerCarriedFootprint_eq X keep hS hn a hm]
  exact congrArg (cylLiftFirstHistoryCarriedFootprint (Y).history.lower) (Subtype.ext ha.symm)

/-- The original and restricted inner states have the same support and read the
same configuration there. -/
theorem auxiliaryLiftFirstRestrictedInnerIndex_on_support
    (d : CylHistoryInnerDefect (Y).history.lower) :
    let a := (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS d).val.val
    d.val.support = a.support ∧
      ∀ c, axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.val.support →
        d.val.configuration c = a.configuration c := by
  have hn : N₁ ≠ 0 := by
    intro hz
    have he : (Y).history.lower.innerDefects = ∅ := dite_eq_right (not_ne_iff.mpr hz)
    exact Finset.notMem_empty d.val (he ▸ d.2)
  have hd := d.2
  change d.val ∈ auxiliaryLiftFirstRestrictedInnerFamily X keep hS at hd
  rw [auxiliaryLiftFirstRestrictedInnerFamily, dite_eq_left hn] at hd
  let a := (auxiliaryLiftFirstRestrictedInnerRebaseEquiv X keep hS hn).symm ⟨d.val, hd⟩
  have ha := congrArg Subtype.val ((auxiliaryLiftFirstRestrictedInnerRebaseEquiv X keep hS hn).apply_symm_apply
    (⟨d.val, hd⟩ : ↥(cylRebasedFamily GI (auxiliaryLiftFirstRestrictedInnerDefect X keep hS hn))))
  change auxiliaryLiftFirstRestrictedInnerDefect X keep hS hn a = d.val at ha
  have hindex : (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS d).val.val = a.val := by
    unfold auxiliaryLiftFirstRestrictedInnerIndexEquiv
    rw [dite_eq_left hn]
    rfl
  dsimp only
  rw [hindex, ← ha]
  refine ⟨rfl, fun c hc => ?_⟩
  change cylSingleRebase a.val _ c = _
  rw [cylSingleRebase_apply]
  exact ite_eq_left (show axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 a.val.support from hc)

/-- Each retained lower state carries its original reference footprint. -/
theorem auxiliaryLiftFirstRestrictedLowerIndex_footprint (d : CylHistoryDefect (Y).history.lower) :
    cylLiftFirstHistoryAssignedFootprint (Y).history.lower d =
      cylLiftFirstHistoryAssignedFootprint LX (auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS d).val := by
  rcases d with d | d
  · rfl
  · exact auxiliaryLiftFirstRestrictedInnerIndex_carriedFootprint X keep hS d

/-- The actual lower overlap graph after deletion is induced on exactly the
vertices of the retained lower components. -/
def auxiliaryLiftFirstRestrictedLowerGraphIso :
    cylLiftFirstHistoryOverlapGraph (Y).history.lower ≃g
      (cylLiftFirstHistoryOverlapGraph LX).induce
        {d | keepLower ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk d)} where
  toEquiv := auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS
  map_rel_iff' := by
    let e := auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS
    intro d e'
    change (((e d).val ≠ (e e').val) ∧
        (cylLiftFirstHistoryAssignedFootprint LX (e d).val ∩
          cylLiftFirstHistoryAssignedFootprint LX (e e').val).Nonempty) ↔
      (d ≠ e' ∧ (cylLiftFirstHistoryAssignedFootprint (Y).history.lower d ∩
          cylLiftFirstHistoryAssignedFootprint (Y).history.lower e').Nonempty)
    rw [← auxiliaryLiftFirstRestrictedLowerIndex_footprint X keep hS d,
      ← auxiliaryLiftFirstRestrictedLowerIndex_footprint X keep hS e']
    exact and_congr (not_congr ((Subtype.val_injective.comp e.injective).eq_iff)) Iff.rfl

/-- The lower components of the restricted history are exactly the retained original ones. -/
def auxiliaryLiftFirstRestrictedLowerComponentEquiv :
    (cylLiftFirstHistoryOverlapGraph (Y).history.lower).ConnectedComponent ≃
      {C : (cylLiftFirstHistoryOverlapGraph LX).ConnectedComponent // keepLower C} :=
  (auxiliaryLiftFirstRestrictedLowerGraphIso X keep hS).connectedComponentEquiv.trans
    (inducedKeptComponentsEquiv _ _)

end LowerIndex

section BaseIndex

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Y" => auxiliaryLiftFirstRestrictedHistory X keep hS
local notation "LX" => X.history.lower
local notation "FX" => X.history.verticalDefects
local notation "GL" => cylLiftFirstHistoryOverlapGraph LX
local notation "keepLower" => auxiliaryLiftFirstRetainLowerComponent X keep

/-- The footprint of a retained lower component is the complete original footprint. -/
theorem auxiliaryLiftFirstRestrictedLowerComponent_footprint
    (C : (cylLiftFirstHistoryOverlapGraph (Y).history.lower).ConnectedComponent) :
    cylLiftFirstHistoryFootprint (Y).history.lower C =
      cylLiftFirstHistoryFootprint LX (auxiliaryLiftFirstRestrictedLowerComponentEquiv X keep hS C).val := by
  let e := auxiliaryLiftFirstRestrictedLowerGraphIso X keep hS
  let s := C.isoEquivSupp e
  have hs := inducedKeptComponentsEquiv_support GL keepLower (e.connectedComponentEquiv C)
  ext q
  simp only [cylLiftFirstHistoryFootprint, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, hq⟩
    let b := s ⟨a, ha⟩
    exact ⟨b.val.val, hs ▸ Set.mem_image_of_mem _ b.2,
      (auxiliaryLiftFirstRestrictedLowerIndex_footprint X keep hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    obtain ⟨b, hb, rfl⟩ := hs.symm ▸ ha
    let d := s.symm ⟨b, hb⟩
    have he : e d.val = b := congrArg Subtype.val (s.apply_symm_apply ⟨b, hb⟩)
    refine ⟨d.val, d.2, ?_⟩
    rw [auxiliaryLiftFirstRestrictedLowerIndex_footprint, show
      auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS d.val = b from he]
    exact hq

local notation "LY" => auxiliaryLiftFirstRestrictedTwoStepHistory X keep hS
local notation "FY" => CylCompleteHistory.verticalDefects (AuxiliaryInterfaceHistory.history (auxiliaryLiftFirstRestrictedHistory X keep hS))
local notation "GB" => cylLiftFirstInterfaceBaseOverlapGraph LX FX
local notation "GV" => cylLiftFirstInterfaceRetainedVerticalDefects X.history keep

/-- A retained vertical state has its original vertical index. -/
def auxiliaryLiftFirstRestrictedVerticalIndexEquiv :
    ↥FY ≃ {d : ↥FX // keep ((GB).connectedComponentMk (.inr d))} :=
  (auxiliaryLiftFirstRestrictedVerticalRebaseEquiv X keep hS).symm.trans
    (auxiliaryLiftFirstSelectedVerticalIndexEquiv X keep)

/-- Restriction reuses a vertical state's support and its spins on that support. -/
theorem auxiliaryLiftFirstRestrictedVerticalIndex_on_support (d : ↥FY) :
    let a := (auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS d).val.val
    d.val.support = a.support ∧
      ∀ c, axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support →
        d.val.configuration c = a.configuration c := by
  let e := auxiliaryLiftFirstRestrictedVerticalRebaseEquiv X keep hS
  let a : ↥GV := e.symm d
  have he := congrArg Subtype.val (e.apply_symm_apply d)
  change auxiliaryLiftFirstRestrictedVerticalDefect X keep hS a = d.val at he
  change d.val.support = a.val.support ∧ _
  rw [← he]
  refine ⟨rfl, fun c hc => ?_⟩
  change cylSingleRebase a.val _ c = _
  rw [cylSingleRebase_apply]
  exact ite_eq_left (show axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 a.val.support from hc)

/-- A restricted base object has the same original index, among the selected base components. -/
def auxiliaryLiftFirstRestrictedBaseIndexEquiv :
    CylLiftFirstInterfaceBaseObject LY FY ≃ keptComponentVertices GB keep :=
  (Equiv.sumCongr (auxiliaryLiftFirstRestrictedLowerComponentEquiv X keep hS)
    (auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS)).trans
      (Equiv.subtypeSum (p := fun a => keep ((GB).connectedComponentMk a))).symm

/-- Every base object of the restricted history keeps its original assigned footprint. -/
theorem auxiliaryLiftFirstRestrictedBaseIndex_footprint (d : CylLiftFirstInterfaceBaseObject LY FY) :
    cylLiftFirstInterfaceBaseAssignedFootprint LY FY d =
      cylLiftFirstInterfaceBaseAssignedFootprint LX FX (auxiliaryLiftFirstRestrictedBaseIndexEquiv X keep hS d).val := by
  rcases d with C | d
  · exact auxiliaryLiftFirstRestrictedLowerComponent_footprint X keep hS C
  · let e := auxiliaryLiftFirstRestrictedVerticalRebaseEquiv X keep hS
    let a : ↥GV := e.symm d
    have he := congrArg (fun b : ↥FY => b.val.support) (e.apply_symm_apply d)
    change a.val.support = d.val.support at he
    change cylLiftFirstFaces (auxiliaryPeriodMap S) 2 (auxiliaryReference S) d.val.support =
      cylLiftFirstFaces (auxiliaryPeriodMap S) 2 (auxiliaryReference S) a.val.support
    rw [he]

/-- The base overlap graph of a restricted history is the induced graph of the
selected components of the original history. -/
def auxiliaryLiftFirstRestrictedBaseGraphIso :
    cylLiftFirstInterfaceBaseOverlapGraph LY FY ≃g (GB).induce (keptComponentVertices GB keep) where
  toEquiv := auxiliaryLiftFirstRestrictedBaseIndexEquiv X keep hS
  map_rel_iff' := by
    let e := auxiliaryLiftFirstRestrictedBaseIndexEquiv X keep hS
    intro a b
    change (((e a).val ≠ (e b).val) ∧
        (cylLiftFirstInterfaceBaseAssignedFootprint LX FX (e a).val ∩
          cylLiftFirstInterfaceBaseAssignedFootprint LX FX (e b).val).Nonempty) ↔
      (a ≠ b ∧ (cylLiftFirstInterfaceBaseAssignedFootprint LY FY a ∩
          cylLiftFirstInterfaceBaseAssignedFootprint LY FY b).Nonempty)
    rw [← auxiliaryLiftFirstRestrictedBaseIndex_footprint X keep hS a,
      ← auxiliaryLiftFirstRestrictedBaseIndex_footprint X keep hS b]
    exact and_congr (not_congr (Subtype.val_injective.comp e.injective).eq_iff) Iff.rfl

/-- The base components of a restricted history are precisely the selected original components. -/
def auxiliaryLiftFirstRestrictedBaseComponentEquiv :
    AuxiliaryLiftFirstBaseComponent Y ≃ {C : AuxiliaryLiftFirstBaseComponent X // keep C} :=
  (auxiliaryLiftFirstRestrictedBaseGraphIso X keep hS).connectedComponentEquiv.trans
    (inducedKeptComponentsEquiv _ _)

/-- The original base-component index of a restricted base object is its component before restriction. -/
theorem auxiliaryLiftFirstRestrictedBaseComponent_mk (d : CylLiftFirstInterfaceBaseObject LY FY) :
    (auxiliaryLiftFirstRestrictedBaseComponentEquiv X keep hS
      ((cylLiftFirstInterfaceBaseOverlapGraph LY FY).connectedComponentMk d)).val =
      (GB).connectedComponentMk (auxiliaryLiftFirstRestrictedBaseIndexEquiv X keep hS d).val :=
  rfl

/-- The original lower base object of a retained defect is obtained by recovering its lower index. -/
theorem auxiliaryLiftFirstRestrictedLowerBaseObject (d : CylHistoryDefect LY) :
    (auxiliaryLiftFirstRestrictedBaseIndexEquiv X keep hS (cylLiftFirstInterfaceLowerBaseObject LY FY d)).val =
      cylLiftFirstInterfaceLowerBaseObject LX FX (auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS d).val :=
  rfl

/-- Deletion preserves the old footprint of every retained base component. -/
theorem auxiliaryLiftFirstRestrictedBaseComponent_oldFootprint (C : AuxiliaryLiftFirstBaseComponent Y) :
    (cylLiftFirstInterfaceBaseFootprintComponents LY FY C).1 =
      (cylLiftFirstInterfaceBaseFootprintComponents LX FX (auxiliaryLiftFirstRestrictedBaseComponentEquiv X keep hS C).val).1 := by
  let e := auxiliaryLiftFirstRestrictedBaseGraphIso X keep hS
  let s := C.isoEquivSupp e
  have hs := inducedKeptComponentsEquiv_support GB keep (e.connectedComponentEquiv C)
  ext q
  simp only [cylLiftFirstInterfaceBaseFootprintComponents, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, hq⟩
    let b := s ⟨a, ha⟩
    exact ⟨b.val.val, hs ▸ Set.mem_image_of_mem _ b.2,
      (auxiliaryLiftFirstRestrictedBaseIndex_footprint X keep hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    obtain ⟨b, hb, rfl⟩ := hs.symm ▸ ha
    let d := s.symm ⟨b, hb⟩
    have he : e d.val = b := congrArg Subtype.val (s.apply_symm_apply ⟨b, hb⟩)
    refine ⟨d.val, d.2, ?_⟩
    rw [auxiliaryLiftFirstRestrictedBaseIndex_footprint, show
      auxiliaryLiftFirstRestrictedBaseIndexEquiv X keep hS d.val = b from he]
    exact hq

/-- Restricting an already retained history pulls a selection back to the original components. -/
def auxiliaryLiftFirstRestrictedSelection (pick : AuxiliaryLiftFirstBaseComponent X → Prop) :
    AuxiliaryLiftFirstBaseComponent Y → Prop :=
  fun C => pick (auxiliaryLiftFirstRestrictedBaseComponentEquiv X keep hS C).val

variable (pick : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "keepY" => auxiliaryLiftFirstRestrictedSelection X keep hS pick
local notation "keepBoth" => (fun C => keep C ∧ pick C)

/-- The original index of a lower defect converts the second selection into the
intersection of the two original selections. -/
theorem auxiliaryLiftFirstRestrictedLowerIndex_selected
    (d : CylHistoryDefect LY) :
    keepY ((cylLiftFirstInterfaceBaseOverlapGraph LY FY).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LY FY d)) ↔
    keepBoth ((GB).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LX FX (auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS d).val)) := by
  have hkeep := (auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS d).2
  unfold auxiliaryLiftFirstRestrictedSelection
  rw [auxiliaryLiftFirstRestrictedBaseComponent_mk, auxiliaryLiftFirstRestrictedLowerBaseObject]
  exact ⟨fun hp => ⟨hkeep, hp⟩, And.right⟩

/-- The original index of a vertical defect converts the second selection into
the intersection of the two original selections. -/
theorem auxiliaryLiftFirstRestrictedVerticalIndex_selected (d : ↥FY) :
    keepY ((cylLiftFirstInterfaceBaseOverlapGraph LY FY).connectedComponentMk (.inr d)) ↔
    keepBoth ((GB).connectedComponentMk (.inr (auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS d).val)) := by
  have hkeep := (auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS d).2
  unfold auxiliaryLiftFirstRestrictedSelection
  rw [auxiliaryLiftFirstRestrictedBaseComponent_mk]
  exact ⟨fun hp => ⟨hkeep, hp⟩, And.right⟩

end BaseIndex

section Nested

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
  (pick : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "Y" => auxiliaryLiftFirstRestrictedHistory X keep hS
local notation "LX" => X.history.lower
local notation "FX" => X.history.verticalDefects
local notation "LY" => auxiliaryLiftFirstRestrictedTwoStepHistory X keep hS
local notation "FY" => CylCompleteHistory.verticalDefects (AuxiliaryInterfaceHistory.history (auxiliaryLiftFirstRestrictedHistory X keep hS))
local notation "keepY" => auxiliaryLiftFirstRestrictedSelection X keep hS pick
local notation "keepBoth" => auxiliaryIntersectSelection keep pick
local notation "GX" => cylLiftFirstInterfaceBaseOverlapGraph LX FX
local notation "GY" => cylLiftFirstInterfaceBaseOverlapGraph LY FY

/-- The outer states in a second restriction are exactly those from the common selection. -/
def auxiliaryLiftFirstNestedOuterIndexEquiv :
    ↥(cylLiftFirstInterfaceRetainedOuterDefects LY FY keepY) ≃
      ↥(cylLiftFirstInterfaceRetainedOuterDefects LX FX keepBoth) := by
  unfold cylLiftFirstInterfaceRetainedOuterDefects
  refine finsetNestedFilterEquiv (auxiliaryLiftFirstRestrictedOuterIndexEquiv X keep)
    (fun a => pick ((GX).connectedComponentMk (cylLiftFirstInterfaceLowerBaseObject LX FX (.inl a)))) ?_ ?_
  · intro a
    simp only [a.2, exists_prop_of_true, auxiliaryLiftFirstRestrictedSelection,
      auxiliaryLiftFirstRestrictedBaseComponent_mk, auxiliaryLiftFirstRestrictedLowerBaseObject]
    rfl
  · intro b
    simp only [b.2, exists_prop_of_true, auxiliaryLiftFirstRetainLowerComponent, cylLiftFirstInterfaceLowerBaseObject,
      auxiliaryIntersectSelection]

/-- The inner states in a second restriction are indexed by the original states kept twice. -/
def auxiliaryLiftFirstNestedInnerIndexEquiv :
    ↥(cylLiftFirstInterfaceRetainedInnerDefects LY FY keepY) ≃
      ↥(cylLiftFirstInterfaceRetainedInnerDefects LX FX keepBoth) := by
  unfold cylLiftFirstInterfaceRetainedInnerDefects
  refine finsetNestedFilterEquiv (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS)
    (fun a => pick ((GX).connectedComponentMk (cylLiftFirstInterfaceLowerBaseObject LX FX (.inr a)))) ?_ ?_
  · intro a
    simp only [a.2, exists_prop_of_true, auxiliaryLiftFirstRestrictedSelection,
      auxiliaryLiftFirstRestrictedBaseComponent_mk, auxiliaryLiftFirstRestrictedLowerBaseObject]
    rfl
  · intro b
    simp only [b.2, exists_prop_of_true, auxiliaryLiftFirstRetainLowerComponent, cylLiftFirstInterfaceLowerBaseObject,
      auxiliaryIntersectSelection]

/-- The vertical states in a second restriction are indexed by the original states kept twice. -/
def auxiliaryLiftFirstNestedVerticalIndexEquiv :
    ↥(cylLiftFirstInterfaceRetainedVerticalDefects (Y).history keepY) ≃
      ↥(cylLiftFirstInterfaceRetainedVerticalDefects X.history keepBoth) := by
  unfold cylLiftFirstInterfaceRetainedVerticalDefects
  refine finsetNestedFilterEquiv (auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS)
    (fun a => pick ((GX).connectedComponentMk (.inr a))) ?_ ?_
  · intro a
    simp only [a.2, exists_prop_of_true, auxiliaryLiftFirstRestrictedSelection]
    rfl
  · intro b
    simp only [b.2, exists_prop_of_true, auxiliaryIntersectSelection]

/-- Successive selections produce the same intermediate as their intersection. -/
theorem auxiliaryLiftFirstRestrictedIntermediate_nested :
    cylLiftFirstInterfaceRestrictedIntermediate LY FY keepY =
      cylLiftFirstInterfaceRestrictedIntermediate LX FX keepBoth := by
  let e := auxiliaryLiftFirstNestedOuterIndexEquiv X keep hS pick
  have he (d : ↥(cylLiftFirstInterfaceRetainedOuterDefects LY FY keepY)) : (e d).val = d.val := rfl
  have hf : cylLiftFirstInterfaceRetainedOuterDefects LY FY keepY =
      cylLiftFirstInterfaceRetainedOuterDefects LX FX keepBoth := by
    ext d
    constructor
    · intro hd
      have hea : (e ⟨d, hd⟩).val = d := he ⟨d, hd⟩
      rw [← hea]
      exact (e ⟨d, hd⟩).2
    · intro hd
      obtain ⟨a, ha⟩ := e.surjective ⟨d, hd⟩
      have hea : a.val = d := (he a).symm.trans (congrArg Subtype.val ha)
      rw [← hea]
      exact a.2
  funext c
  exact combineCylAxisDefectFamily_congr hf _ _ c

/-- Successive selections produce the same lower output as their intersection. -/
theorem auxiliaryLiftFirstRestrictedOutput_nested :
    cylLiftFirstInterfaceRestrictedOutput LY FY keepY = cylLiftFirstInterfaceRestrictedOutput LX FX keepBoth := by
  let e := auxiliaryLiftFirstNestedInnerIndexEquiv X keep hS pick
  unfold cylLiftFirstInterfaceRestrictedOutput
  rw [auxiliaryLiftFirstRestrictedIntermediate_nested]
  symm
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ e e.surjective
  · intro d
    let a : CylHistoryInnerDefect LY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact (auxiliaryLiftFirstRestrictedInnerIndex_on_support X keep hS a).1.symm
  · intro d c hc
    let a : CylHistoryInnerDefect LY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact ((auxiliaryLiftFirstRestrictedInnerIndex_on_support X keep hS a).2 c hc).symm

/-- Successive selections produce the same interface as their intersection. -/
theorem auxiliaryLiftFirstRestrictedInterface_nested :
    cylLiftFirstInterfaceRestrictedInterface (Y).history keepY =
      cylLiftFirstInterfaceRestrictedInterface X.history keepBoth := by
  let e := auxiliaryLiftFirstNestedVerticalIndexEquiv X keep hS pick
  unfold cylLiftFirstInterfaceRestrictedInterface
  have hOut : cylLiftFirstInterfaceRestrictedOutput (Y).history.lower (Y).history.verticalDefects keepY =
      cylLiftFirstInterfaceRestrictedOutput LX FX keepBoth :=
    auxiliaryLiftFirstRestrictedOutput_nested X keep hS pick
  rw [hOut]
  symm
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ e e.surjective
  · intro d
    let a : ↥FY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact (auxiliaryLiftFirstRestrictedVerticalIndex_on_support X keep hS a).1.symm
  · intro d c hc
    let a : ↥FY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact ((auxiliaryLiftFirstRestrictedVerticalIndex_on_support X keep hS a).2 c hc).symm

end Nested

section Expanded

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Y" => auxiliaryLiftFirstRestrictedHistory X keep hS
local notation "E" => auxiliaryLiftFirstRestrictedBaseComponentEquiv X keep hS

/-- An isolated retained base component has the same expanded footprint in the
original history and in the restricted history. -/
theorem auxiliaryLiftFirstRestrictedBaseComponent_expandedFootprint (C : AuxiliaryLiftFirstBaseComponent Y) :
    cylLiftFirstInterfaceExpandedFootprint (Y).history C =
      cylLiftFirstInterfaceExpandedFootprint X.history ((E) C).val := by
  let pick : AuxiliaryLiftFirstBaseComponent X → Prop := (· = ((E) C).val)
  have hY : (fun D => D = C) = auxiliaryLiftFirstRestrictedSelection X keep hS pick := by
    funext D
    apply propext
    exact (Subtype.val_injective.comp (E).injective).eq_iff.symm
  have hX : (auxiliaryIntersectSelection keep pick) = (fun D => D = ((E) C).val) := by
    funext D
    apply propext
    exact ⟨And.right, fun he => ⟨he.symm ▸ ((E) C).2, he⟩⟩
  have hOld :
      (cylLiftFirstInterfaceBaseFootprintComponents (Y).history.lower (Y).history.verticalDefects C).1 =
      (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects ((E) C).val).1 :=
    auxiliaryLiftFirstRestrictedBaseComponent_oldFootprint X keep hS C
  have hI :
      cylLiftFirstInterfaceRestrictedIntermediate (Y).history.lower (Y).history.verticalDefects
          (auxiliaryLiftFirstRestrictedSelection X keep hS pick) =
        cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects (auxiliaryIntersectSelection keep pick) :=
    auxiliaryLiftFirstRestrictedIntermediate_nested X keep hS pick
  have hL :
      cylLiftFirstInterfaceRestrictedOutput (Y).history.lower (Y).history.verticalDefects
          (auxiliaryLiftFirstRestrictedSelection X keep hS pick) =
        cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects (auxiliaryIntersectSelection keep pick) :=
    auxiliaryLiftFirstRestrictedOutput_nested X keep hS pick
  unfold cylLiftFirstInterfaceExpandedFootprint
  dsimp only
  rw [hOld, hY, hI, hL, auxiliaryLiftFirstRestrictedInterface_nested, hX]

/-- The expanded footprint of a retained base component on the matching cylinder is unchanged. -/
theorem auxiliaryLiftFirstRestrictedExpandedFootprint (C : AuxiliaryLiftFirstBaseComponent Y) :
    auxiliaryLiftFirstExpandedFootprint Y C =
      auxiliaryLiftFirstExpandedFootprint X ((E) C).val := by
  apply Finset.coe_injective
  simp only [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset,
    auxiliaryLiftFirstRestrictedBaseComponent_expandedFootprint]

/-- The expanded window of a restriction is the union of the original expanded footprints
of the selected base components. -/
theorem auxiliaryLiftFirstRestrictedExpandedFaces :
    auxiliaryLiftFirstExpandedFaces Y =
      (Finset.univ.filter keep).biUnion (auxiliaryLiftFirstExpandedFootprint X) := by
  ext q
  simp only [auxiliaryLiftFirstExpandedFaces, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter, auxiliaryLiftFirstRestrictedExpandedFootprint]
  exact ⟨fun ⟨C, hC⟩ => ⟨((E) C).val, ((E) C).2, hC⟩, fun ⟨C, hk, hC⟩ => by
    obtain ⟨D, hd⟩ := (E).surjective ⟨C, hk⟩
    exact ⟨D, (congrArg Subtype.val hd).symm ▸ hC⟩⟩

/-- The expanded overlap graph of a restricted history is induced from the original
expanded overlap graph on exactly the selected base-component indices. -/
def auxiliaryLiftFirstRestrictedExpandedGraphIso :
    overlapGraph (auxiliaryLiftFirstExpandedFootprint Y) ≃g
      (overlapGraph (auxiliaryLiftFirstExpandedFootprint X)).induce {C | keep C} where
  toEquiv := E
  map_rel_iff' := by
    intro a b
    change (((E) a).val ≠ ((E) b).val ∧
      ¬ Disjoint (auxiliaryLiftFirstExpandedFootprint X ((E) a).val)
        (auxiliaryLiftFirstExpandedFootprint X ((E) b).val)) ↔
      (a ≠ b ∧ ¬ Disjoint (auxiliaryLiftFirstExpandedFootprint Y a) (auxiliaryLiftFirstExpandedFootprint Y b))
    rw [← auxiliaryLiftFirstRestrictedExpandedFootprint X keep hS a,
      ← auxiliaryLiftFirstRestrictedExpandedFootprint X keep hS b]
    exact and_congr (not_congr (Subtype.val_injective.comp (E).injective).eq_iff) Iff.rfl

end Expanded

section Isolated

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Blocks" => auxiliaryLiftFirstExpandedComponents X
local notation "Q" => auxiliaryLiftFirstExpandedFootprint

/-- Isolating one expanded block leaves a connected expanded overlap graph. -/
theorem auxiliaryLiftFirstIsolatedBlock_expandedConnected
    (K : Finset (AuxiliaryLiftFirstBaseComponent X)) (hK : K ∈ Blocks) :
    (overlapGraph (Q (auxiliaryLiftFirstRestrictedHistory X (· ∈ K) hS))).Connected :=
  (auxiliaryLiftFirstRestrictedExpandedGraphIso X (· ∈ K) hS).connected_iff.mpr
    ((auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).2.1 K hK).2

private theorem overlapGraph_mixedComponents_eq_singleton
    {A D : Type} [Fintype A] [DecidableEq A] [DecidableEq D] (f : A → Finset D)
    (h : (overlapGraph f).Connected) : mixedComponents f Finset.univ = {Finset.univ} := by
  symm
  apply TiltedIsing.Impl.Sos.EnlargedGas.overlapPartition_unique
  refine ⟨by simp, ?_, ?_⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.mp hB
    have : Nonempty A := h.nonempty
    exact ⟨Finset.univ_nonempty, (overlapGraphUnivIso f).connected_iff.mpr h⟩
  · intro B hB B' hB' hne
    exact (hne ((Finset.mem_singleton.mp hB).trans (Finset.mem_singleton.mp hB').symm)).elim

/-- Isolate an actual expanded block as an admissible one-block auxiliary history. -/
def auxiliaryLiftFirstIsolatedBlock (K : ↥Blocks) : AuxiliaryLiftFirstNormalizedBlock S :=
  ⟨auxiliaryLiftFirstRestrictedHistory X (· ∈ K.val) hS, by
    exact overlapGraph_mixedComponents_eq_singleton _
      (auxiliaryLiftFirstIsolatedBlock_expandedConnected X hS K.val K.2)⟩

/-- The isolated block's expanded window is exactly the original block's window. -/
theorem auxiliaryLiftFirstIsolatedBlock_window (K : ↥Blocks) :
    auxiliaryLiftFirstExpandedFaces (auxiliaryLiftFirstIsolatedBlock X hS K).val =
      K.val.biUnion (Q X) := by
  rw [auxiliaryLiftFirstIsolatedBlock, auxiliaryLiftFirstRestrictedExpandedFaces]
  simp

end Isolated

end
end TiltedIsing.Impl.Interface
