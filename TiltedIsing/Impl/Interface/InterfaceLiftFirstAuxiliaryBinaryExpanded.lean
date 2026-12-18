-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBinaryGraphs
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryBlocks
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Expanded blocks under binary insertion

The expanded footprints of both inputs remain exact, with no cross
overlap edges. Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

section Restrictions

private theorem auxiliaryLiftFirstRetainedInner_mem {S : InterfaceMatchingSector}
    (A : AuxiliaryInterfaceHistory S) (keep : AuxiliaryLiftFirstBaseComponent A → Prop)
    (a : CylHistoryInnerDefect A.history.lower) :
    a.val ∈ cylLiftFirstInterfaceRetainedInnerDefects A.history.lower A.history.verticalDefects keep ↔
      keep ((cylLiftFirstInterfaceBaseOverlapGraph A.history.lower A.history.verticalDefects).connectedComponentMk
        (cylLiftFirstInterfaceLowerBaseObject A.history.lower A.history.verticalDefects (.inr a))) := by
  simp only [cylLiftFirstInterfaceRetainedInnerDefects, Finset.mem_filter, a.2, true_and, exists_prop_of_true]

private theorem auxiliaryLiftFirstRetainedVertical_mem {S : InterfaceMatchingSector}
    (A : AuxiliaryInterfaceHistory S) (keep : AuxiliaryLiftFirstBaseComponent A → Prop)
    (a : ↥A.history.verticalDefects) :
    a.val ∈ cylLiftFirstInterfaceRetainedVerticalDefects A.history keep ↔
      keep ((cylLiftFirstInterfaceBaseOverlapGraph A.history.lower A.history.verticalDefects).connectedComponentMk
        (.inr a)) := by
  simp only [cylLiftFirstInterfaceRetainedVerticalDefects, Finset.mem_filter, a.2, true_and, exists_prop_of_true]

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Z" => auxiliaryLiftFirstUnionHistory X Y h hS
local notation "LX" => X.history.lower
local notation "LY" => Y.history.lower
local notation "LZ" => auxiliaryLiftFirstUnionTwoStepHistory X Y h hS
local notation "FX" => X.history.verticalDefects
local notation "FY" => Y.history.verticalDefects
local notation "FZ" => auxiliaryLiftFirstUnionVerticalFamily X Y h hS
local notation "EXY" => auxiliaryLiftFirstUnionBaseComponentEquiv X Y h hS
local notation "OXY" => auxiliaryLiftFirstUnionBaseObjectEquiv X Y h hS
local notation "DXY" => auxiliaryLiftFirstUnionLowerDefectEquiv X Y h hS

/-- The merged base component of a left object is the inclusion of its original component. -/
theorem auxiliaryLiftFirstUnionBaseComponent_mk_left (a : CylLiftFirstInterfaceBaseObject LX FX) :
    (cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk (OXY (.inl a)) =
      EXY (.inl ((cylLiftFirstInterfaceBaseOverlapGraph LX FX).connectedComponentMk a)) :=
  rfl

/-- The merged base component of a right object is the inclusion of its original component. -/
theorem auxiliaryLiftFirstUnionBaseComponent_mk_right (a : CylLiftFirstInterfaceBaseObject LY FY) :
    (cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk (OXY (.inr a)) =
      EXY (.inr ((cylLiftFirstInterfaceBaseOverlapGraph LY FY).connectedComponentMk a)) :=
  rfl

private theorem auxiliaryLiftFirstUnionLowerBaseObject_left (d : CylHistoryDefect LX) :
    cylLiftFirstInterfaceLowerBaseObject LZ FZ (DXY (.inl d)) =
      OXY (.inl (cylLiftFirstInterfaceLowerBaseObject LX FX d)) := rfl

private theorem auxiliaryLiftFirstUnionLowerBaseObject_right (d : CylHistoryDefect LY) :
    cylLiftFirstInterfaceLowerBaseObject LZ FZ (DXY (.inr d)) =
      OXY (.inr (cylLiftFirstInterfaceLowerBaseObject LY FY d)) := rfl

section Left

/-- The part of a merged component selection inherited from the left history. -/
def auxiliaryLiftFirstUnionSelectionLeft (keep : AuxiliaryLiftFirstBaseComponent X → Prop) :
    AuxiliaryLiftFirstBaseComponent Z → Prop :=
  fun C => ∃ D, EXY (.inl D) = C ∧ keep D

variable (keep : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "keepZ" => auxiliaryLiftFirstUnionSelectionLeft X Y h hS keep

@[simp] theorem auxiliaryLiftFirstUnionSelectionLeft_inl (D : AuxiliaryLiftFirstBaseComponent X) :
    keepZ (EXY (.inl D)) ↔ keep D := by
  simp [auxiliaryLiftFirstUnionSelectionLeft, (EXY).injective.eq_iff]

@[simp] theorem auxiliaryLiftFirstUnionSelectionLeft_inr (D : AuxiliaryLiftFirstBaseComponent Y) :
    ¬ keepZ (EXY (.inr D)) := by
  simp [auxiliaryLiftFirstUnionSelectionLeft, (EXY).injective.eq_iff]

private theorem auxiliaryLiftFirstUnionLower_keep_left (d : CylHistoryDefect LX) :
    keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LZ FZ (DXY (.inl d)))) ↔
    keep ((cylLiftFirstInterfaceBaseOverlapGraph LX FX).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LX FX d)) := by
  rw [auxiliaryLiftFirstUnionLowerBaseObject_left, auxiliaryLiftFirstUnionBaseComponent_mk_left,
    auxiliaryLiftFirstUnionSelectionLeft_inl]

private theorem auxiliaryLiftFirstUnionLower_keep_right (d : CylHistoryDefect LY) :
    ¬ keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LZ FZ (DXY (.inr d)))) := by
  rw [auxiliaryLiftFirstUnionLowerBaseObject_right, auxiliaryLiftFirstUnionBaseComponent_mk_right]
  exact auxiliaryLiftFirstUnionSelectionLeft_inr X Y h hS keep _

private theorem auxiliaryLiftFirstUnionOuter_retained_left (a : CylHistoryOuterDefect LX) :
    a.val ∈ cylLiftFirstInterfaceRetainedOuterDefects LZ FZ keepZ ↔
      a.val ∈ cylLiftFirstInterfaceRetainedOuterDefects LX FX keep := by
  simp only [cylLiftFirstInterfaceRetainedOuterDefects, Finset.mem_filter]
  have ha : a.val ∈ (LZ).outerDefects := Finset.mem_union_left _ a.2
  simp only [a.2, ha, true_and, exists_prop_of_true]
  exact auxiliaryLiftFirstUnionLower_keep_left X Y h hS keep (.inl a)

private theorem auxiliaryLiftFirstUnionOuter_not_retained_right (a : CylHistoryOuterDefect LY) :
    a.val ∉ cylLiftFirstInterfaceRetainedOuterDefects LZ FZ keepZ := by
  simp only [cylLiftFirstInterfaceRetainedOuterDefects, Finset.mem_filter]
  rintro ⟨_, ha, hkeep⟩
  exact auxiliaryLiftFirstUnionLower_keep_right X Y h hS keep (.inl a) hkeep

/-- Restricting the merged first stage to a selection in the left history
recovers its original retained outer states. -/
theorem auxiliaryLiftFirstUnionRetainedOuter_left :
    cylLiftFirstInterfaceRetainedOuterDefects LZ FZ keepZ = cylLiftFirstInterfaceRetainedOuterDefects LX FX keep := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hd).1 with hdX | hdY
    · exact (auxiliaryLiftFirstUnionOuter_retained_left X Y h hS keep ⟨d, hdX⟩).mp hd
    · exact (auxiliaryLiftFirstUnionOuter_not_retained_right X Y h hS keep ⟨d, hdY⟩ hd).elim
  · intro hd
    exact (auxiliaryLiftFirstUnionOuter_retained_left X Y h hS keep
      ⟨d, (Finset.mem_filter.mp hd).1⟩).mpr hd

/-- The restricted intermediate surface is read directly from the selected left states. -/
theorem auxiliaryLiftFirstUnionRestrictedIntermediate_left :
    cylLiftFirstInterfaceRestrictedIntermediate LZ FZ keepZ =
      cylLiftFirstInterfaceRestrictedIntermediate LX FX keep := by
  funext c
  exact combineCylAxisDefectFamily_congr (auxiliaryLiftFirstUnionRetainedOuter_left X Y h hS keep)
    _ _ c

private theorem auxiliaryLiftFirstUnionInner_retained_left (a : CylHistoryInnerDefect LX) :
    (auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS (auxiliaryInner_active_of_mem X a) a) ∈
        cylLiftFirstInterfaceRetainedInnerDefects LZ FZ keepZ ↔
      a.val ∈ cylLiftFirstInterfaceRetainedInnerDefects LX FX keep := by
  let hn := auxiliaryInner_active_of_mem X a
  have ha : auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inl ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact (auxiliaryLiftFirstRetainedInner_mem Z keepZ b).trans
    ((auxiliaryLiftFirstUnionLower_keep_left X Y h hS keep (.inr a)).trans
      (auxiliaryLiftFirstRetainedInner_mem X keep a).symm)

private theorem auxiliaryLiftFirstUnionInner_not_retained_right (a : CylHistoryInnerDefect LY) :
    auxiliaryLiftFirstUnionInnerDefectRight X Y h hS (auxiliaryInner_active_of_mem Y a) a ∉
      cylLiftFirstInterfaceRetainedInnerDefects LZ FZ keepZ := by
  let hn := auxiliaryInner_active_of_mem Y a
  have ha : auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inr ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact fun hmem => auxiliaryLiftFirstUnionLower_keep_right X Y h hS keep (.inr a)
    ((auxiliaryLiftFirstRetainedInner_mem Z keepZ b).mp hmem)

/-- The restricted lower output of a union, read on a selection of the left history. -/
theorem auxiliaryLiftFirstUnionRestrictedOutput_left :
    cylLiftFirstInterfaceRestrictedOutput LZ FZ keepZ = cylLiftFirstInterfaceRestrictedOutput LX FX keep := by
  let F := cylLiftFirstInterfaceRetainedInnerDefects LX FX keep
  let G := cylLiftFirstInterfaceRetainedInnerDefects LZ FZ keepZ
  let original (d : ↥F) : CylHistoryInnerDefect LX := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryLiftFirstUnionInner_retained_left X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ (LZ).innerDefects := (Finset.mem_filter.mp d.2).1
    have hn := auxiliaryInner_active_of_mem Z (⟨d.val, hd⟩ : CylHistoryInnerDefect LZ)
    rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn _).mp hd with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hmem := (auxiliaryLiftFirstUnionInner_retained_left X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
    · exact (auxiliaryLiftFirstUnionInner_not_retained_right X Y h hS keep a (ha.symm ▸ d.2)).elim
  unfold cylLiftFirstInterfaceRestrictedOutput
  rw [auxiliaryLiftFirstUnionRestrictedIntermediate_left]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryLiftFirstUnionIntermediate X Y h) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

private theorem auxiliaryLiftFirstUnionVertical_retained_left (a : ↥FX) :
    auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS a ∈
        cylLiftFirstInterfaceRetainedVerticalDefects (Z).history keepZ ↔
      a.val ∈ cylLiftFirstInterfaceRetainedVerticalDefects X.history keep := by
  have ha : auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS a ∈ FZ :=
    Finset.mem_union_left _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  refine (auxiliaryLiftFirstRetainedVertical_mem Z keepZ b).trans
    (Iff.trans ?_ (auxiliaryLiftFirstRetainedVertical_mem X keep a).symm)
  change keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inl (.inr a)))) ↔ _
  rw [auxiliaryLiftFirstUnionBaseComponent_mk_left, auxiliaryLiftFirstUnionSelectionLeft_inl]

private theorem auxiliaryLiftFirstUnionVertical_not_retained_right (a : ↥FY) :
    auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS a ∉
      cylLiftFirstInterfaceRetainedVerticalDefects (Z).history keepZ := by
  have ha : auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS a ∈ FZ :=
    Finset.mem_union_right _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  intro hmem
  have hkeep := (auxiliaryLiftFirstRetainedVertical_mem Z keepZ b).mp hmem
  change keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inr (.inr a)))) at hkeep
  rw [auxiliaryLiftFirstUnionBaseComponent_mk_right] at hkeep
  exact auxiliaryLiftFirstUnionSelectionLeft_inr X Y h hS keep _ hkeep

/-- The restricted interface of a union recovers the selected interface of its left input. -/
theorem auxiliaryLiftFirstUnionRestrictedInterface_left :
    cylLiftFirstInterfaceRestrictedInterface (Z).history keepZ =
      cylLiftFirstInterfaceRestrictedInterface X.history keep := by
  let F := cylLiftFirstInterfaceRetainedVerticalDefects X.history keep
  let G := cylLiftFirstInterfaceRetainedVerticalDefects (Z).history keepZ
  let original (d : ↥F) : ↥FX := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryLiftFirstUnionVertical_retained_left X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ FZ := (Finset.mem_filter.mp d.2).1
    rcases Finset.mem_union.mp hd with hdX | hdY
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdX
      have hmem := (auxiliaryLiftFirstUnionVertical_retained_left X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdY
      exact (auxiliaryLiftFirstUnionVertical_not_retained_right X Y h hS keep a (ha.symm ▸ d.2)).elim
  unfold cylLiftFirstInterfaceRestrictedInterface
  have hOutput : cylLiftFirstInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects keepZ =
      cylLiftFirstInterfaceRestrictedOutput LX FX keep :=
    auxiliaryLiftFirstUnionRestrictedOutput_left X Y h hS keep
  rw [hOutput]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryLiftFirstUnionFinal X Y h hS) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

end Left

section Right

/-- The part of a merged component selection inherited from the right history. -/
def auxiliaryLiftFirstUnionSelectionRight (keep : AuxiliaryLiftFirstBaseComponent Y → Prop) :
    AuxiliaryLiftFirstBaseComponent Z → Prop :=
  fun C => ∃ D, EXY (.inr D) = C ∧ keep D

variable (keep : AuxiliaryLiftFirstBaseComponent Y → Prop)

local notation "keepZ" => auxiliaryLiftFirstUnionSelectionRight X Y h hS keep

@[simp] theorem auxiliaryLiftFirstUnionSelectionRight_inr (D : AuxiliaryLiftFirstBaseComponent Y) :
    keepZ (EXY (.inr D)) ↔ keep D := by
  simp [auxiliaryLiftFirstUnionSelectionRight, (EXY).injective.eq_iff]

@[simp] theorem auxiliaryLiftFirstUnionSelectionRight_inl (D : AuxiliaryLiftFirstBaseComponent X) :
    ¬ keepZ (EXY (.inl D)) := by
  simp [auxiliaryLiftFirstUnionSelectionRight, (EXY).injective.eq_iff]

private theorem auxiliaryLiftFirstUnionLower_right_selected (d : CylHistoryDefect LY) :
    keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LZ FZ (DXY (.inr d)))) ↔
    keep ((cylLiftFirstInterfaceBaseOverlapGraph LY FY).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LY FY d)) := by
  rw [auxiliaryLiftFirstUnionLowerBaseObject_right, auxiliaryLiftFirstUnionBaseComponent_mk_right,
    auxiliaryLiftFirstUnionSelectionRight_inr]

private theorem auxiliaryLiftFirstUnionLower_left_excluded (d : CylHistoryDefect LX) :
    ¬ keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject LZ FZ (DXY (.inl d)))) := by
  rw [auxiliaryLiftFirstUnionLowerBaseObject_left, auxiliaryLiftFirstUnionBaseComponent_mk_left]
  exact auxiliaryLiftFirstUnionSelectionRight_inl X Y h hS keep _

private theorem auxiliaryLiftFirstUnionOuter_retained_right (a : CylHistoryOuterDefect LY) :
    a.val ∈ cylLiftFirstInterfaceRetainedOuterDefects LZ FZ keepZ ↔
      a.val ∈ cylLiftFirstInterfaceRetainedOuterDefects LY FY keep := by
  simp only [cylLiftFirstInterfaceRetainedOuterDefects, Finset.mem_filter]
  have ha : a.val ∈ (LZ).outerDefects := Finset.mem_union_right _ a.2
  simp only [a.2, ha, true_and, exists_prop_of_true]
  exact auxiliaryLiftFirstUnionLower_right_selected X Y h hS keep (.inl a)

private theorem auxiliaryLiftFirstUnionOuter_not_retained_left (a : CylHistoryOuterDefect LX) :
    a.val ∉ cylLiftFirstInterfaceRetainedOuterDefects LZ FZ keepZ := by
  simp only [cylLiftFirstInterfaceRetainedOuterDefects, Finset.mem_filter]
  rintro ⟨_, ha, hkeep⟩
  exact auxiliaryLiftFirstUnionLower_left_excluded X Y h hS keep (.inl a) hkeep

/-- Restricting the merged first stage to a selection in the right history
recovers its original retained outer states. -/
theorem auxiliaryLiftFirstUnionRetainedOuter_right :
    cylLiftFirstInterfaceRetainedOuterDefects LZ FZ keepZ = cylLiftFirstInterfaceRetainedOuterDefects LY FY keep := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hd).1 with hdX | hdY
    · exact (auxiliaryLiftFirstUnionOuter_not_retained_left X Y h hS keep ⟨d, hdX⟩ hd).elim
    · exact (auxiliaryLiftFirstUnionOuter_retained_right X Y h hS keep ⟨d, hdY⟩).mp hd
  · intro hd
    exact (auxiliaryLiftFirstUnionOuter_retained_right X Y h hS keep
      ⟨d, (Finset.mem_filter.mp hd).1⟩).mpr hd

/-- The restricted intermediate surface is read directly from the selected right states. -/
theorem auxiliaryLiftFirstUnionRestrictedIntermediate_right :
    cylLiftFirstInterfaceRestrictedIntermediate LZ FZ keepZ =
      cylLiftFirstInterfaceRestrictedIntermediate LY FY keep := by
  funext c
  exact combineCylAxisDefectFamily_congr (auxiliaryLiftFirstUnionRetainedOuter_right X Y h hS keep)
    _ _ c

private theorem auxiliaryLiftFirstUnionInner_retained_right (a : CylHistoryInnerDefect LY) :
    (auxiliaryLiftFirstUnionInnerDefectRight X Y h hS (auxiliaryInner_active_of_mem Y a) a) ∈
        cylLiftFirstInterfaceRetainedInnerDefects LZ FZ keepZ ↔
      a.val ∈ cylLiftFirstInterfaceRetainedInnerDefects LY FY keep := by
  let hn := auxiliaryInner_active_of_mem Y a
  have ha : auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inr ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact (auxiliaryLiftFirstRetainedInner_mem Z keepZ b).trans
    ((auxiliaryLiftFirstUnionLower_right_selected X Y h hS keep (.inr a)).trans
      (auxiliaryLiftFirstRetainedInner_mem Y keep a).symm)

private theorem auxiliaryLiftFirstUnionInner_not_retained_left (a : CylHistoryInnerDefect LX) :
    auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS (auxiliaryInner_active_of_mem X a) a ∉
      cylLiftFirstInterfaceRetainedInnerDefects LZ FZ keepZ := by
  let hn := auxiliaryInner_active_of_mem X a
  have ha : auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inl ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact fun hmem => auxiliaryLiftFirstUnionLower_left_excluded X Y h hS keep (.inr a)
    ((auxiliaryLiftFirstRetainedInner_mem Z keepZ b).mp hmem)

/-- The restricted lower output of a union, read on a selection of the right history. -/
theorem auxiliaryLiftFirstUnionRestrictedOutput_right :
    cylLiftFirstInterfaceRestrictedOutput LZ FZ keepZ = cylLiftFirstInterfaceRestrictedOutput LY FY keep := by
  let F := cylLiftFirstInterfaceRetainedInnerDefects LY FY keep
  let G := cylLiftFirstInterfaceRetainedInnerDefects LZ FZ keepZ
  let original (d : ↥F) : CylHistoryInnerDefect LY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryLiftFirstUnionInner_retained_right X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ (LZ).innerDefects := (Finset.mem_filter.mp d.2).1
    have hn := auxiliaryInner_active_of_mem Z (⟨d.val, hd⟩ : CylHistoryInnerDefect LZ)
    rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn _).mp hd with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (auxiliaryLiftFirstUnionInner_not_retained_left X Y h hS keep a (ha.symm ▸ d.2)).elim
    · have hmem := (auxiliaryLiftFirstUnionInner_retained_right X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
  unfold cylLiftFirstInterfaceRestrictedOutput
  rw [auxiliaryLiftFirstUnionRestrictedIntermediate_right]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryLiftFirstUnionIntermediate X Y h) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

private theorem auxiliaryLiftFirstUnionVertical_retained_right (a : ↥FY) :
    auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS a ∈
        cylLiftFirstInterfaceRetainedVerticalDefects (Z).history keepZ ↔
      a.val ∈ cylLiftFirstInterfaceRetainedVerticalDefects Y.history keep := by
  have ha : auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS a ∈ FZ :=
    Finset.mem_union_right _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  refine (auxiliaryLiftFirstRetainedVertical_mem Z keepZ b).trans
    (Iff.trans ?_ (auxiliaryLiftFirstRetainedVertical_mem Y keep a).symm)
  change keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inr (.inr a)))) ↔ _
  rw [auxiliaryLiftFirstUnionBaseComponent_mk_right, auxiliaryLiftFirstUnionSelectionRight_inr]

private theorem auxiliaryLiftFirstUnionVertical_not_retained_left (a : ↥FX) :
    auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS a ∉
      cylLiftFirstInterfaceRetainedVerticalDefects (Z).history keepZ := by
  have ha : auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS a ∈ FZ :=
    Finset.mem_union_left _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  intro hmem
  have hkeep := (auxiliaryLiftFirstRetainedVertical_mem Z keepZ b).mp hmem
  change keepZ ((cylLiftFirstInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inl (.inr a)))) at hkeep
  rw [auxiliaryLiftFirstUnionBaseComponent_mk_left] at hkeep
  exact auxiliaryLiftFirstUnionSelectionRight_inl X Y h hS keep _ hkeep

/-- The restricted interface of a union recovers the selected interface of its right input. -/
theorem auxiliaryLiftFirstUnionRestrictedInterface_right :
    cylLiftFirstInterfaceRestrictedInterface (Z).history keepZ =
      cylLiftFirstInterfaceRestrictedInterface Y.history keep := by
  let F := cylLiftFirstInterfaceRetainedVerticalDefects Y.history keep
  let G := cylLiftFirstInterfaceRetainedVerticalDefects (Z).history keepZ
  let original (d : ↥F) : ↥FY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryLiftFirstUnionVertical_retained_right X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ FZ := (Finset.mem_filter.mp d.2).1
    rcases Finset.mem_union.mp hd with hdX | hdY
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdX
      exact (auxiliaryLiftFirstUnionVertical_not_retained_left X Y h hS keep a (ha.symm ▸ d.2)).elim
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdY
      have hmem := (auxiliaryLiftFirstUnionVertical_retained_right X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
  unfold cylLiftFirstInterfaceRestrictedInterface
  have hOutput : cylLiftFirstInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects keepZ =
      cylLiftFirstInterfaceRestrictedOutput LY FY keep :=
    auxiliaryLiftFirstUnionRestrictedOutput_right X Y h hS keep
  rw [hOutput]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryLiftFirstUnionFinal X Y h hS) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

end Right

end Restrictions

section ExpandedFootprints

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Z" => auxiliaryLiftFirstUnionHistory X Y h hS
local notation "EXY" => auxiliaryLiftFirstUnionBaseComponentEquiv X Y h hS

/-- An inserted left component retains its entire isolated expanded footprint. -/
theorem auxiliaryLiftFirstUnionExpandedFootprint_left (C : AuxiliaryLiftFirstBaseComponent X) :
    cylLiftFirstInterfaceExpandedFootprint (Z).history (EXY (.inl C)) =
      cylLiftFirstInterfaceExpandedFootprint X.history C := by
  let keep : AuxiliaryLiftFirstBaseComponent X → Prop := (· = C)
  have hselect : (fun D => D = EXY (.inl C)) = auxiliaryLiftFirstUnionSelectionLeft X Y h hS keep := by
    funext D
    apply propext
    exact ⟨fun he => ⟨C, he.symm, rfl⟩, fun ⟨A, he, hA⟩ => he.symm.trans (congrArg (fun B => EXY (.inl B)) hA)⟩
  have hOld :
      (cylLiftFirstInterfaceBaseFootprintComponents (Z).history.lower (Z).history.verticalDefects
        (EXY (.inl C))).1 =
      (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1 :=
    auxiliaryLiftFirstUnionBaseComponent_oldFootprint_left X Y h hS C
  have hIntermediate :
      cylLiftFirstInterfaceRestrictedIntermediate (Z).history.lower (Z).history.verticalDefects
          (auxiliaryLiftFirstUnionSelectionLeft X Y h hS keep) =
        cylLiftFirstInterfaceRestrictedIntermediate X.history.lower X.history.verticalDefects keep :=
    auxiliaryLiftFirstUnionRestrictedIntermediate_left X Y h hS keep
  have hOutput :
      cylLiftFirstInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects
          (auxiliaryLiftFirstUnionSelectionLeft X Y h hS keep) =
        cylLiftFirstInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep :=
    auxiliaryLiftFirstUnionRestrictedOutput_left X Y h hS keep
  unfold cylLiftFirstInterfaceExpandedFootprint
  dsimp only
  rw [hOld, hselect, hIntermediate, hOutput, auxiliaryLiftFirstUnionRestrictedInterface_left]

/-- The quotient expanded footprint of an inserted left component is unchanged. -/
theorem auxiliaryLiftFirstUnionExpandedFootprint_finset_left (C : AuxiliaryLiftFirstBaseComponent X) :
    auxiliaryLiftFirstExpandedFootprint Z (EXY (.inl C)) = auxiliaryLiftFirstExpandedFootprint X C := by
  apply Finset.coe_injective
  simp only [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset,
    auxiliaryLiftFirstUnionExpandedFootprint_left]

/-- An inserted right component retains its entire isolated expanded footprint. -/
theorem auxiliaryLiftFirstUnionExpandedFootprint_right (C : AuxiliaryLiftFirstBaseComponent Y) :
    cylLiftFirstInterfaceExpandedFootprint (Z).history (EXY (.inr C)) =
      cylLiftFirstInterfaceExpandedFootprint Y.history C := by
  let keep : AuxiliaryLiftFirstBaseComponent Y → Prop := (· = C)
  have hselect : (fun D => D = EXY (.inr C)) = auxiliaryLiftFirstUnionSelectionRight X Y h hS keep := by
    funext D
    apply propext
    exact ⟨fun he => ⟨C, he.symm, rfl⟩, fun ⟨A, he, hA⟩ => he.symm.trans (congrArg (fun B => EXY (.inr B)) hA)⟩
  have hOld :
      (cylLiftFirstInterfaceBaseFootprintComponents (Z).history.lower (Z).history.verticalDefects
        (EXY (.inr C))).1 =
      (cylLiftFirstInterfaceBaseFootprintComponents Y.history.lower Y.history.verticalDefects C).1 :=
    auxiliaryLiftFirstUnionBaseComponent_oldFootprint_right X Y h hS C
  have hIntermediate :
      cylLiftFirstInterfaceRestrictedIntermediate (Z).history.lower (Z).history.verticalDefects
          (auxiliaryLiftFirstUnionSelectionRight X Y h hS keep) =
        cylLiftFirstInterfaceRestrictedIntermediate Y.history.lower Y.history.verticalDefects keep :=
    auxiliaryLiftFirstUnionRestrictedIntermediate_right X Y h hS keep
  have hOutput :
      cylLiftFirstInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects
          (auxiliaryLiftFirstUnionSelectionRight X Y h hS keep) =
        cylLiftFirstInterfaceRestrictedOutput Y.history.lower Y.history.verticalDefects keep :=
    auxiliaryLiftFirstUnionRestrictedOutput_right X Y h hS keep
  unfold cylLiftFirstInterfaceExpandedFootprint
  dsimp only
  rw [hOld, hselect, hIntermediate, hOutput, auxiliaryLiftFirstUnionRestrictedInterface_right]

/-- The quotient expanded footprint of an inserted right component is unchanged. -/
theorem auxiliaryLiftFirstUnionExpandedFootprint_finset_right (C : AuxiliaryLiftFirstBaseComponent Y) :
    auxiliaryLiftFirstExpandedFootprint Z (EXY (.inr C)) = auxiliaryLiftFirstExpandedFootprint Y C := by
  apply Finset.coe_injective
  simp only [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset,
    auxiliaryLiftFirstUnionExpandedFootprint_right]

/-- The complete expanded window of a binary insertion is exactly the union
of its original expanded windows. -/
theorem auxiliaryLiftFirstUnionExpandedFaces :
    auxiliaryLiftFirstExpandedFaces Z = auxiliaryLiftFirstExpandedFaces X ∪ auxiliaryLiftFirstExpandedFaces Y := by
  ext q
  simp only [auxiliaryLiftFirstExpandedFaces, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨C, rfl⟩ := (EXY).surjective B
    rcases C with C | C
    · exact Or.inl ⟨C, auxiliaryLiftFirstUnionExpandedFootprint_finset_left X Y h hS C ▸ hB⟩
    · exact Or.inr ⟨C, auxiliaryLiftFirstUnionExpandedFootprint_finset_right X Y h hS C ▸ hB⟩
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · exact ⟨EXY (.inl C), (auxiliaryLiftFirstUnionExpandedFootprint_finset_left X Y h hS C).symm ▸ hC⟩
    · exact ⟨EXY (.inr C), (auxiliaryLiftFirstUnionExpandedFootprint_finset_right X Y h hS C).symm ▸ hC⟩

end ExpandedFootprints

section ExpandedGraphs

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Z" => auxiliaryLiftFirstUnionHistory X Y h hS
local notation "EXY" => auxiliaryLiftFirstUnionBaseComponentEquiv X Y h hS
local notation "Q" => auxiliaryLiftFirstExpandedFootprint

/-- Both input expanded overlap graphs embed as disjoint summands of the
inserted history's expanded overlap graph. -/
def auxiliaryLiftFirstUnionExpandedGraphIso :
    (overlapGraph (Q X)).sum (overlapGraph (Q Y)) ≃g overlapGraph (Q Z) where
  toEquiv := EXY
  map_rel_iff' := by
    have hcross (a : AuxiliaryLiftFirstBaseComponent X) (b : AuxiliaryLiftFirstBaseComponent Y) :
        Disjoint (Q X a) (Q Y b) := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      exact Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hq⟩)
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hq'⟩)
    rintro (a | a) (b | b)
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryLiftFirstUnionExpandedFootprint_finset_left,
        (EXY).injective.eq_iff]
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryLiftFirstUnionExpandedFootprint_finset_left,
        auxiliaryLiftFirstUnionExpandedFootprint_finset_right, hcross]
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryLiftFirstUnionExpandedFootprint_finset_left,
        auxiliaryLiftFirstUnionExpandedFootprint_finset_right, fun b a => (hcross a b).symm]
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryLiftFirstUnionExpandedFootprint_finset_right,
        (EXY).injective.eq_iff]

/-- Graph isomorphism adapted to the carrier of the actual expanded blocks. -/
def auxiliaryLiftFirstUnionExpandedInducedGraphIso :
    (((overlapGraph (Q X)).induce (↑(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent X)) : Set _)).sum
      ((overlapGraph (Q Y)).induce (↑(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent Y)) : Set _))) ≃g
      (overlapGraph (Q Z)).induce (↑(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent Z)) : Set _) :=
  ((overlapGraphUnivIso (Q X)).sumCongr (overlapGraphUnivIso (Q Y))).trans
    ((auxiliaryLiftFirstUnionExpandedGraphIso X Y h hS).trans (overlapGraphUnivIso (Q Z)).symm)

/-- Include the base components of an expanded left block into the merged history. -/
def auxiliaryLiftFirstUnionExpandedBlock_left (K : Finset (AuxiliaryLiftFirstBaseComponent X)) :
    Finset (AuxiliaryLiftFirstBaseComponent Z) :=
  K.map ⟨fun C => EXY (.inl C), (EXY).injective.comp Sum.inl_injective⟩

private theorem auxiliaryLiftFirstUnion_mixedComponent_left
    (C : ((overlapGraph (Q X)).induce
      (↑(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent X)) : Set _)).ConnectedComponent) :
    let e := auxiliaryLiftFirstUnionExpandedInducedGraphIso X Y h hS
    mixedComponent (Q Z) Finset.univ
      (e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inl C))) =
    auxiliaryLiftFirstUnionExpandedBlock_left X Y h hS (mixedComponent (Q X) Finset.univ C) := by
  dsimp only
  let e := auxiliaryLiftFirstUnionExpandedInducedGraphIso X Y h hS
  let CZ := e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inl C))
  have he : CZ.supp = (fun a => e (.inl a)) '' C.supp := sumGraphComponent_support_left e C
  ext d
  constructor
  · intro hd
    obtain ⟨hdU, hdC⟩ := (mem_mixedComponent _ _ CZ d).mp hd
    have hdS : (⟨d, hdU⟩ : ↥(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent Z))) ∈ CZ.supp := hdC
    obtain ⟨a, ha, hea⟩ := he ▸ hdS
    exact Finset.mem_map.mpr ⟨a.val, (mem_mixedComponent _ _ C a.val).mpr ⟨a.2, ha⟩,
      congrArg Subtype.val hea⟩
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨haU, haC⟩ := (mem_mixedComponent _ _ C a).mp ha
    have hm : e (.inl ⟨a, haU⟩) ∈ CZ.supp := he.symm ▸ (Set.mem_image_of_mem _ haC)
    exact (mem_mixedComponent _ _ CZ _).mpr ⟨(e (.inl ⟨a, haU⟩)).2, hm⟩

/-- Include the base components of an expanded right block into the merged history. -/
def auxiliaryLiftFirstUnionExpandedBlock_right (K : Finset (AuxiliaryLiftFirstBaseComponent Y)) :
    Finset (AuxiliaryLiftFirstBaseComponent Z) :=
  K.map ⟨fun C => EXY (.inr C), (EXY).injective.comp Sum.inr_injective⟩

private theorem auxiliaryLiftFirstUnion_mixedComponent_right
    (C : ((overlapGraph (Q Y)).induce
      (↑(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent Y)) : Set _)).ConnectedComponent) :
    let e := auxiliaryLiftFirstUnionExpandedInducedGraphIso X Y h hS
    mixedComponent (Q Z) Finset.univ
      (e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inr C))) =
    auxiliaryLiftFirstUnionExpandedBlock_right X Y h hS (mixedComponent (Q Y) Finset.univ C) := by
  dsimp only
  let e := auxiliaryLiftFirstUnionExpandedInducedGraphIso X Y h hS
  let CZ := e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inr C))
  have he : CZ.supp = (fun a => e (.inr a)) '' C.supp := sumGraphComponent_support_right e C
  ext d
  constructor
  · intro hd
    obtain ⟨hdU, hdC⟩ := (mem_mixedComponent _ _ CZ d).mp hd
    have hdS : (⟨d, hdU⟩ : ↥(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent Z))) ∈ CZ.supp := hdC
    obtain ⟨a, ha, hea⟩ := he ▸ hdS
    exact Finset.mem_map.mpr ⟨a.val, (mem_mixedComponent _ _ C a.val).mpr ⟨a.2, ha⟩,
      congrArg Subtype.val hea⟩
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨haU, haC⟩ := (mem_mixedComponent _ _ C a).mp ha
    have hm : e (.inr ⟨a, haU⟩) ∈ CZ.supp := he.symm ▸ (Set.mem_image_of_mem _ haC)
    exact (mem_mixedComponent _ _ CZ _).mpr ⟨(e (.inr ⟨a, haU⟩)).2, hm⟩

/-- The canonical expanded blocks of the insertion are precisely the expanded
blocks of either input, with their base-component indices transported. -/
theorem auxiliaryLiftFirstUnionExpandedComponents :
    auxiliaryLiftFirstExpandedComponents Z =
      (auxiliaryLiftFirstExpandedComponents X).image (auxiliaryLiftFirstUnionExpandedBlock_left X Y h hS) ∪
      (auxiliaryLiftFirstExpandedComponents Y).image (auxiliaryLiftFirstUnionExpandedBlock_right X Y h hS) := by
  let e := auxiliaryLiftFirstUnionExpandedInducedGraphIso X Y h hS
  let b := (sumGraphComponentEquiv _ _).trans e.connectedComponentEquiv
  ext K
  simp only [auxiliaryLiftFirstExpandedComponents, TiltedIsing.Impl.Sos.EnlargedGas.mem_mixedComponents, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨D, rfl⟩ := b.surjective C
    rcases D with D | D
    · exact Or.inl ⟨_, ⟨D, rfl⟩, (auxiliaryLiftFirstUnion_mixedComponent_left X Y h hS D).symm⟩
    · exact Or.inr ⟨_, ⟨D, rfl⟩, (auxiliaryLiftFirstUnion_mixedComponent_right X Y h hS D).symm⟩
  · rintro (⟨_, ⟨D, rfl⟩, rfl⟩ | ⟨_, ⟨D, rfl⟩, rfl⟩)
    · exact ⟨b (.inl D), auxiliaryLiftFirstUnion_mixedComponent_left X Y h hS D⟩
    · exact ⟨b (.inr D), auxiliaryLiftFirstUnion_mixedComponent_right X Y h hS D⟩

end ExpandedGraphs

end
end TiltedIsing.Impl.Interface
