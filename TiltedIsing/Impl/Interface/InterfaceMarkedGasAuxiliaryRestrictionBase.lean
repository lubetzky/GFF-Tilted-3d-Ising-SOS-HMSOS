-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionIndex

/-! # Base overlap components retained by auxiliary restriction -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Y" => auxiliaryRestrictedHistory X keep hS
local notation "LX" => X.history.lower
local notation "FX" => X.history.verticalDefects
local notation "GL" => cylHistoryOverlapGraph LX
local notation "keepLower" => auxiliaryRetainLowerComponent X keep

/-- The footprint of a retained lower component is the complete original footprint. -/
theorem auxiliaryRestrictedLowerComponent_footprint
    (C : (cylHistoryOverlapGraph (Y).history.lower).ConnectedComponent) :
    cylHistoryFootprint (Y).history.lower C =
      cylHistoryFootprint LX (auxiliaryRestrictedLowerComponentEquiv X keep hS C).val := by
  let e := auxiliaryRestrictedLowerGraphIso X keep hS
  let s := C.isoEquivSupp e
  have hs := inducedKeptComponentsEquiv_support GL keepLower (e.connectedComponentEquiv C)
  ext q
  simp only [cylHistoryFootprint, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, hq⟩
    let b := s ⟨a, ha⟩
    exact ⟨b.val.val, hs ▸ Set.mem_image_of_mem _ b.2,
      (auxiliaryRestrictedLowerIndex_footprint X keep hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    obtain ⟨b, hb, rfl⟩ := hs.symm ▸ ha
    let d := s.symm ⟨b, hb⟩
    have he : e d.val = b := congrArg Subtype.val (s.apply_symm_apply ⟨b, hb⟩)
    refine ⟨d.val, d.2, ?_⟩
    rw [auxiliaryRestrictedLowerIndex_footprint, show
      auxiliaryRestrictedLowerIndexEquiv X keep hS d.val = b from he]
    exact hq

local notation "LY" => auxiliaryRestrictedTwoStepHistory X keep hS
local notation "FY" => CylCompleteHistory.verticalDefects (AuxiliaryInterfaceHistory.history (auxiliaryRestrictedHistory X keep hS))
local notation "GB" => cylInterfaceBaseOverlapGraph LX FX
local notation "GV" => cylInterfaceRetainedVerticalDefects X.history keep

/-- A retained vertical state has its original vertical index. -/
def auxiliaryRestrictedVerticalIndexEquiv :
    ↥FY ≃ {d : ↥FX // keep ((GB).connectedComponentMk (.inr d))} :=
  (auxiliaryRestrictedVerticalRebaseEquiv X keep hS).symm.trans
    (auxiliarySelectedVerticalIndexEquiv X keep)

/-- Restriction reuses a vertical state's support and its spins on that support. -/
theorem auxiliaryRestrictedVerticalIndex_on_support (d : ↥FY) :
    let a := (auxiliaryRestrictedVerticalIndexEquiv X keep hS d).val.val
    d.val.support = a.support ∧
      ∀ c, axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support →
        d.val.configuration c = a.configuration c := by
  let e := auxiliaryRestrictedVerticalRebaseEquiv X keep hS
  let a : ↥GV := e.symm d
  have he := congrArg Subtype.val (e.apply_symm_apply d)
  change auxiliaryRestrictedVerticalDefect X keep hS a = d.val at he
  change d.val.support = a.val.support ∧ _
  rw [← he]
  refine ⟨rfl, fun c hc => ?_⟩
  change cylSingleRebase a.val _ c = _
  rw [cylSingleRebase_apply]
  exact ite_eq_left (show axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 a.val.support from hc)

/-- A restricted base object has the same original index, among the selected base components. -/
def auxiliaryRestrictedBaseIndexEquiv :
    CylInterfaceBaseObject LY FY ≃ keptComponentVertices GB keep :=
  (Equiv.sumCongr (auxiliaryRestrictedLowerComponentEquiv X keep hS)
    (auxiliaryRestrictedVerticalIndexEquiv X keep hS)).trans
      (Equiv.subtypeSum (p := fun a => keep ((GB).connectedComponentMk a))).symm

/-- Every base object of the restricted history keeps its original assigned footprint. -/
theorem auxiliaryRestrictedBaseIndex_footprint (d : CylInterfaceBaseObject LY FY) :
    cylInterfaceBaseAssignedFootprint LY FY d =
      cylInterfaceBaseAssignedFootprint LX FX (auxiliaryRestrictedBaseIndexEquiv X keep hS d).val := by
  rcases d with C | d
  · exact auxiliaryRestrictedLowerComponent_footprint X keep hS C
  · let e := auxiliaryRestrictedVerticalRebaseEquiv X keep hS
    let a : ↥GV := e.symm d
    have he := congrArg (fun b : ↥FY => b.val.support) (e.apply_symm_apply d)
    change a.val.support = d.val.support at he
    change axisReferenceFootprint 2 (auxiliaryReference S) (nbhd2
        (cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support)) =
      axisReferenceFootprint 2 (auxiliaryReference S) (nbhd2
        (cylAxisSupportLift (auxiliaryPeriodMap S) 2 a.val.support))
    rw [he]

/-- The base overlap graph of a restricted history is the induced graph of the
selected components of the original history. -/
def auxiliaryRestrictedBaseGraphIso :
    cylInterfaceBaseOverlapGraph LY FY ≃g (GB).induce (keptComponentVertices GB keep) where
  toEquiv := auxiliaryRestrictedBaseIndexEquiv X keep hS
  map_rel_iff' := by
    let e := auxiliaryRestrictedBaseIndexEquiv X keep hS
    intro a b
    change (((e a).val ≠ (e b).val) ∧
        (cylInterfaceBaseAssignedFootprint LX FX (e a).val ∩
          cylInterfaceBaseAssignedFootprint LX FX (e b).val).Nonempty) ↔
      (a ≠ b ∧ (cylInterfaceBaseAssignedFootprint LY FY a ∩
          cylInterfaceBaseAssignedFootprint LY FY b).Nonempty)
    rw [← auxiliaryRestrictedBaseIndex_footprint X keep hS a,
      ← auxiliaryRestrictedBaseIndex_footprint X keep hS b]
    exact and_congr (not_congr (Subtype.val_injective.comp e.injective).eq_iff) Iff.rfl

/-- The base components of a restricted history are precisely the selected original components. -/
def auxiliaryRestrictedBaseComponentEquiv :
    AuxiliaryHistoryBaseComponent Y ≃ {C : AuxiliaryHistoryBaseComponent X // keep C} :=
  (auxiliaryRestrictedBaseGraphIso X keep hS).connectedComponentEquiv.trans
    (inducedKeptComponentsEquiv _ _)

/-- The original base-component index of a restricted base object is its component before restriction. -/
theorem auxiliaryRestrictedBaseComponent_mk (d : CylInterfaceBaseObject LY FY) :
    (auxiliaryRestrictedBaseComponentEquiv X keep hS
      ((cylInterfaceBaseOverlapGraph LY FY).connectedComponentMk d)).val =
      (GB).connectedComponentMk (auxiliaryRestrictedBaseIndexEquiv X keep hS d).val :=
  rfl

/-- The original lower base object of a retained defect is obtained by recovering its lower index. -/
theorem auxiliaryRestrictedLowerBaseObject (d : CylHistoryDefect LY) :
    (auxiliaryRestrictedBaseIndexEquiv X keep hS (cylInterfaceLowerBaseObject LY FY d)).val =
      cylInterfaceLowerBaseObject LX FX (auxiliaryRestrictedLowerIndexEquiv X keep hS d).val :=
  rfl

/-- Deletion preserves the old footprint of every retained base component. -/
theorem auxiliaryRestrictedBaseComponent_oldFootprint (C : AuxiliaryHistoryBaseComponent Y) :
    (cylInterfaceBaseFootprintComponents LY FY C).1 =
      (cylInterfaceBaseFootprintComponents LX FX (auxiliaryRestrictedBaseComponentEquiv X keep hS C).val).1 := by
  let e := auxiliaryRestrictedBaseGraphIso X keep hS
  let s := C.isoEquivSupp e
  have hs := inducedKeptComponentsEquiv_support GB keep (e.connectedComponentEquiv C)
  ext q
  simp only [cylInterfaceBaseFootprintComponents, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, hq⟩
    let b := s ⟨a, ha⟩
    exact ⟨b.val.val, hs ▸ Set.mem_image_of_mem _ b.2,
      (auxiliaryRestrictedBaseIndex_footprint X keep hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    obtain ⟨b, hb, rfl⟩ := hs.symm ▸ ha
    let d := s.symm ⟨b, hb⟩
    have he : e d.val = b := congrArg Subtype.val (s.apply_symm_apply ⟨b, hb⟩)
    refine ⟨d.val, d.2, ?_⟩
    rw [auxiliaryRestrictedBaseIndex_footprint, show
      auxiliaryRestrictedBaseIndexEquiv X keep hS d.val = b from he]
    exact hq

/-- Restricting an already retained history pulls a selection back to the original components. -/
def auxiliaryRestrictedSelection (pick : AuxiliaryHistoryBaseComponent X → Prop) :
    AuxiliaryHistoryBaseComponent Y → Prop :=
  fun C => pick (auxiliaryRestrictedBaseComponentEquiv X keep hS C).val

variable (pick : AuxiliaryHistoryBaseComponent X → Prop)

local notation "keepY" => auxiliaryRestrictedSelection X keep hS pick
local notation "keepBoth" => (fun C => keep C ∧ pick C)

/-- The original index of a lower defect converts the second selection into the
intersection of the two original selections. -/
theorem auxiliaryRestrictedLowerIndex_selected
    (d : CylHistoryDefect LY) :
    keepY ((cylInterfaceBaseOverlapGraph LY FY).connectedComponentMk
      (cylInterfaceLowerBaseObject LY FY d)) ↔
    keepBoth ((GB).connectedComponentMk
      (cylInterfaceLowerBaseObject LX FX (auxiliaryRestrictedLowerIndexEquiv X keep hS d).val)) := by
  have hkeep := (auxiliaryRestrictedLowerIndexEquiv X keep hS d).2
  unfold auxiliaryRestrictedSelection
  rw [auxiliaryRestrictedBaseComponent_mk, auxiliaryRestrictedLowerBaseObject]
  exact ⟨fun hp => ⟨hkeep, hp⟩, And.right⟩

/-- The original index of a vertical defect converts the second selection into
the intersection of the two original selections. -/
theorem auxiliaryRestrictedVerticalIndex_selected (d : ↥FY) :
    keepY ((cylInterfaceBaseOverlapGraph LY FY).connectedComponentMk (.inr d)) ↔
    keepBoth ((GB).connectedComponentMk (.inr (auxiliaryRestrictedVerticalIndexEquiv X keep hS d).val)) := by
  have hkeep := (auxiliaryRestrictedVerticalIndexEquiv X keep hS d).2
  unfold auxiliaryRestrictedSelection
  rw [auxiliaryRestrictedBaseComponent_mk]
  exact ⟨fun hp => ⟨hkeep, hp⟩, And.right⟩

end
end TiltedIsing.Impl.Interface
