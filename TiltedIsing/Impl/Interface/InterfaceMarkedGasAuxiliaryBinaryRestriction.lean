-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryBaseGraph
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Restricting a merged auxiliary history to its original components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A family reindexing preserving supports and their spin values preserves
the patch on any common reference. -/
theorem rebaseCylAxisDefectPatch_congr_on_support
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
    {τ ρ : Cube → Bool}
    {F : Finset (CylAxisDefect P i τ)} {G : Finset (CylAxisDefect P i ρ)}
    (hF : CylAxisDefectFamilySeparated F) (hG : CylAxisDefectFamilySeparated G)
    (f : ↥F → ↥G) (hf : Function.Surjective f)
    (hs : ∀ d, (f d).val.support = d.val.support)
    (hc : ∀ (d : ↥F) (c : Cube), axisPlanePoint i c ∈ cylAxisSupportLift P i d.val.support →
      (f d).val.configuration c = d.val.configuration c)
    (r : Cube → Bool) :
    rebaseCylAxisDefectPatch G hG r = rebaseCylAxisDefectPatch F hF r := by
  funext c
  by_cases hmem : ∃ d : ↥F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.val.support
  · obtain ⟨d, hd⟩ := hmem
    have hg : axisPlanePoint i c ∈ cylAxisSupportLift P i (f d).val.support := by
      rwa [hs]
    rw [rebaseCylAxisDefectPatch, ite_eq_left ⟨(f d).val, (f d).2, hg⟩,
      combineCylAxisDefectFamily_eq_on_support _ _ _ (f d).2 c hg,
      rebaseCylAxisDefectPatch, ite_eq_left ⟨d.val, d.2, hd⟩,
      combineCylAxisDefectFamily_eq_on_support _ _ _ d.2 c hd, hc d c hd]
  · have hx : ¬ ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support :=
      fun ⟨d, hd, hd'⟩ => hmem ⟨⟨d, hd⟩, hd'⟩
    have hy : ¬ ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support := by
      rintro ⟨d, hd, hd'⟩
      obtain ⟨a, ha⟩ := hf ⟨d, hd⟩
      have he : d.support = a.val.support := (congrArg (fun b : ↥G => b.val.support) ha).symm.trans (hs a)
      exact hmem ⟨a, he ▸ hd'⟩
    rw [rebaseCylAxisDefectPatch, ite_eq_right hy, rebaseCylAxisDefectPatch, ite_eq_right hx]

private theorem auxiliaryRetainedInner_mem {S : InterfaceMatchingSector}
    (A : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent A → Prop)
    (a : CylHistoryInnerDefect A.history.lower) :
    a.val ∈ cylInterfaceRetainedInnerDefects A.history.lower A.history.verticalDefects keep ↔
      keep ((cylInterfaceBaseOverlapGraph A.history.lower A.history.verticalDefects).connectedComponentMk
        (cylInterfaceLowerBaseObject A.history.lower A.history.verticalDefects (.inr a))) := by
  simp only [cylInterfaceRetainedInnerDefects, Finset.mem_filter, a.2, true_and, exists_prop_of_true]

private theorem auxiliaryRetainedVertical_mem {S : InterfaceMatchingSector}
    (A : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent A → Prop)
    (a : ↥A.history.verticalDefects) :
    a.val ∈ cylInterfaceRetainedVerticalDefects A.history keep ↔
      keep ((cylInterfaceBaseOverlapGraph A.history.lower A.history.verticalDefects).connectedComponentMk
        (.inr a)) := by
  simp only [cylInterfaceRetainedVerticalDefects, Finset.mem_filter, a.2, true_and, exists_prop_of_true]

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Z" => auxiliaryUnionHistory X Y h hS
local notation "LX" => X.history.lower
local notation "LY" => Y.history.lower
local notation "LZ" => auxiliaryUnionTwoStepHistory X Y h hS
local notation "FX" => X.history.verticalDefects
local notation "FY" => Y.history.verticalDefects
local notation "FZ" => auxiliaryUnionVerticalFamily X Y h hS
local notation "EXY" => auxiliaryUnionBaseComponentEquiv X Y h hS
local notation "OXY" => auxiliaryUnionBaseObjectEquiv X Y h hS
local notation "DXY" => auxiliaryUnionLowerDefectEquiv X Y h hS

/-- The merged base component of a left object is the inclusion of its original component. -/
theorem auxiliaryUnionBaseComponent_mk_left (a : CylInterfaceBaseObject LX FX) :
    (cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk (OXY (.inl a)) =
      EXY (.inl ((cylInterfaceBaseOverlapGraph LX FX).connectedComponentMk a)) :=
  rfl

/-- The merged base component of a right object is the inclusion of its original component. -/
theorem auxiliaryUnionBaseComponent_mk_right (a : CylInterfaceBaseObject LY FY) :
    (cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk (OXY (.inr a)) =
      EXY (.inr ((cylInterfaceBaseOverlapGraph LY FY).connectedComponentMk a)) :=
  rfl

private theorem auxiliaryUnionLowerBaseObject_left (d : CylHistoryDefect LX) :
    cylInterfaceLowerBaseObject LZ FZ (DXY (.inl d)) =
      OXY (.inl (cylInterfaceLowerBaseObject LX FX d)) := rfl

private theorem auxiliaryUnionLowerBaseObject_right (d : CylHistoryDefect LY) :
    cylInterfaceLowerBaseObject LZ FZ (DXY (.inr d)) =
      OXY (.inr (cylInterfaceLowerBaseObject LY FY d)) := rfl

section Left

/-- The part of a merged component selection inherited from the left history. -/
def auxiliaryUnionSelectionLeft (keep : AuxiliaryHistoryBaseComponent X → Prop) :
    AuxiliaryHistoryBaseComponent Z → Prop :=
  fun C => ∃ D, EXY (.inl D) = C ∧ keep D

variable (keep : AuxiliaryHistoryBaseComponent X → Prop)

local notation "keepZ" => auxiliaryUnionSelectionLeft X Y h hS keep

@[simp] theorem auxiliaryUnionSelectionLeft_inl (D : AuxiliaryHistoryBaseComponent X) :
    keepZ (EXY (.inl D)) ↔ keep D := by
  simp [auxiliaryUnionSelectionLeft, (EXY).injective.eq_iff]

@[simp] theorem auxiliaryUnionSelectionLeft_inr (D : AuxiliaryHistoryBaseComponent Y) :
    ¬ keepZ (EXY (.inr D)) := by
  simp [auxiliaryUnionSelectionLeft, (EXY).injective.eq_iff]

private theorem auxiliaryUnionLower_keep_left (d : CylHistoryDefect LX) :
    keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylInterfaceLowerBaseObject LZ FZ (DXY (.inl d)))) ↔
    keep ((cylInterfaceBaseOverlapGraph LX FX).connectedComponentMk
      (cylInterfaceLowerBaseObject LX FX d)) := by
  rw [auxiliaryUnionLowerBaseObject_left, auxiliaryUnionBaseComponent_mk_left,
    auxiliaryUnionSelectionLeft_inl]

private theorem auxiliaryUnionLower_keep_right (d : CylHistoryDefect LY) :
    ¬ keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylInterfaceLowerBaseObject LZ FZ (DXY (.inr d)))) := by
  rw [auxiliaryUnionLowerBaseObject_right, auxiliaryUnionBaseComponent_mk_right]
  exact auxiliaryUnionSelectionLeft_inr X Y h hS keep _

private theorem auxiliaryUnionOuter_retained_left (a : CylHistoryOuterDefect LX) :
    a.val ∈ cylInterfaceRetainedOuterDefects LZ FZ keepZ ↔
      a.val ∈ cylInterfaceRetainedOuterDefects LX FX keep := by
  simp only [cylInterfaceRetainedOuterDefects, Finset.mem_filter]
  have ha : a.val ∈ (LZ).outerDefects := Finset.mem_union_left _ a.2
  simp only [a.2, ha, true_and, exists_prop_of_true]
  exact auxiliaryUnionLower_keep_left X Y h hS keep (.inl a)

private theorem auxiliaryUnionOuter_not_retained_right (a : CylHistoryOuterDefect LY) :
    a.val ∉ cylInterfaceRetainedOuterDefects LZ FZ keepZ := by
  simp only [cylInterfaceRetainedOuterDefects, Finset.mem_filter]
  rintro ⟨_, ha, hkeep⟩
  exact auxiliaryUnionLower_keep_right X Y h hS keep (.inl a) hkeep

/-- Restricting the merged first stage to a selection in the left history
recovers its original retained outer states. -/
theorem auxiliaryUnionRetainedOuter_left :
    cylInterfaceRetainedOuterDefects LZ FZ keepZ = cylInterfaceRetainedOuterDefects LX FX keep := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hd).1 with hdX | hdY
    · exact (auxiliaryUnionOuter_retained_left X Y h hS keep ⟨d, hdX⟩).mp hd
    · exact (auxiliaryUnionOuter_not_retained_right X Y h hS keep ⟨d, hdY⟩ hd).elim
  · intro hd
    exact (auxiliaryUnionOuter_retained_left X Y h hS keep
      ⟨d, (Finset.mem_filter.mp hd).1⟩).mpr hd

/-- The restricted intermediate surface is read directly from the selected left states. -/
theorem auxiliaryUnionRestrictedIntermediate_left :
    cylInterfaceRestrictedIntermediate LZ FZ keepZ =
      cylInterfaceRestrictedIntermediate LX FX keep := by
  funext c
  exact combineCylAxisDefectFamily_congr (auxiliaryUnionRetainedOuter_left X Y h hS keep)
    _ _ c

private theorem auxiliaryUnionInner_retained_left (a : CylHistoryInnerDefect LX) :
    (auxiliaryUnionInnerDefectLeft X Y h hS (auxiliaryInner_active_of_mem X a) a) ∈
        cylInterfaceRetainedInnerDefects LZ FZ keepZ ↔
      a.val ∈ cylInterfaceRetainedInnerDefects LX FX keep := by
  let hn := auxiliaryInner_active_of_mem X a
  have ha : auxiliaryUnionInnerDefectLeft X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inl ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact (auxiliaryRetainedInner_mem Z keepZ b).trans
    ((auxiliaryUnionLower_keep_left X Y h hS keep (.inr a)).trans
      (auxiliaryRetainedInner_mem X keep a).symm)

private theorem auxiliaryUnionInner_not_retained_right (a : CylHistoryInnerDefect LY) :
    auxiliaryUnionInnerDefectRight X Y h hS (auxiliaryInner_active_of_mem Y a) a ∉
      cylInterfaceRetainedInnerDefects LZ FZ keepZ := by
  let hn := auxiliaryInner_active_of_mem Y a
  have ha : auxiliaryUnionInnerDefectRight X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inr ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact fun hmem => auxiliaryUnionLower_keep_right X Y h hS keep (.inr a)
    ((auxiliaryRetainedInner_mem Z keepZ b).mp hmem)

/-- The restricted lower output of a union, read on a selection of the left history. -/
theorem auxiliaryUnionRestrictedOutput_left :
    cylInterfaceRestrictedOutput LZ FZ keepZ = cylInterfaceRestrictedOutput LX FX keep := by
  let F := cylInterfaceRetainedInnerDefects LX FX keep
  let G := cylInterfaceRetainedInnerDefects LZ FZ keepZ
  let original (d : ↥F) : CylHistoryInnerDefect LX := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryUnionInner_retained_left X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ (LZ).innerDefects := (Finset.mem_filter.mp d.2).1
    have hn := auxiliaryInner_active_of_mem Z (⟨d.val, hd⟩ : CylHistoryInnerDefect LZ)
    rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn _).mp hd with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hmem := (auxiliaryUnionInner_retained_left X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
    · exact (auxiliaryUnionInner_not_retained_right X Y h hS keep a (ha.symm ▸ d.2)).elim
  unfold cylInterfaceRestrictedOutput
  rw [auxiliaryUnionRestrictedIntermediate_left]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryUnionIntermediate X Y h) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

private theorem auxiliaryUnionVertical_retained_left (a : ↥FX) :
    auxiliaryUnionVerticalDefectLeft X Y h hS a ∈
        cylInterfaceRetainedVerticalDefects (Z).history keepZ ↔
      a.val ∈ cylInterfaceRetainedVerticalDefects X.history keep := by
  have ha : auxiliaryUnionVerticalDefectLeft X Y h hS a ∈ FZ :=
    Finset.mem_union_left _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  refine (auxiliaryRetainedVertical_mem Z keepZ b).trans
    (Iff.trans ?_ (auxiliaryRetainedVertical_mem X keep a).symm)
  change keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inl (.inr a)))) ↔ _
  rw [auxiliaryUnionBaseComponent_mk_left, auxiliaryUnionSelectionLeft_inl]

private theorem auxiliaryUnionVertical_not_retained_right (a : ↥FY) :
    auxiliaryUnionVerticalDefectRight X Y h hS a ∉
      cylInterfaceRetainedVerticalDefects (Z).history keepZ := by
  have ha : auxiliaryUnionVerticalDefectRight X Y h hS a ∈ FZ :=
    Finset.mem_union_right _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  intro hmem
  have hkeep := (auxiliaryRetainedVertical_mem Z keepZ b).mp hmem
  change keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inr (.inr a)))) at hkeep
  rw [auxiliaryUnionBaseComponent_mk_right] at hkeep
  exact auxiliaryUnionSelectionLeft_inr X Y h hS keep _ hkeep

/-- The restricted interface of a union recovers the selected interface of its left input. -/
theorem auxiliaryUnionRestrictedInterface_left :
    cylInterfaceRestrictedInterface (Z).history keepZ =
      cylInterfaceRestrictedInterface X.history keep := by
  let F := cylInterfaceRetainedVerticalDefects X.history keep
  let G := cylInterfaceRetainedVerticalDefects (Z).history keepZ
  let original (d : ↥F) : ↥FX := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryUnionVertical_retained_left X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ FZ := (Finset.mem_filter.mp d.2).1
    rcases Finset.mem_union.mp hd with hdX | hdY
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdX
      have hmem := (auxiliaryUnionVertical_retained_left X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdY
      exact (auxiliaryUnionVertical_not_retained_right X Y h hS keep a (ha.symm ▸ d.2)).elim
  unfold cylInterfaceRestrictedInterface
  have hOutput : cylInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects keepZ =
      cylInterfaceRestrictedOutput LX FX keep :=
    auxiliaryUnionRestrictedOutput_left X Y h hS keep
  rw [hOutput]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryUnionFinal X Y h hS) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

end Left

section Right

/-- The part of a merged component selection inherited from the right history. -/
def auxiliaryUnionSelectionRight (keep : AuxiliaryHistoryBaseComponent Y → Prop) :
    AuxiliaryHistoryBaseComponent Z → Prop :=
  fun C => ∃ D, EXY (.inr D) = C ∧ keep D

variable (keep : AuxiliaryHistoryBaseComponent Y → Prop)

local notation "keepZ" => auxiliaryUnionSelectionRight X Y h hS keep

@[simp] theorem auxiliaryUnionSelectionRight_inr (D : AuxiliaryHistoryBaseComponent Y) :
    keepZ (EXY (.inr D)) ↔ keep D := by
  simp [auxiliaryUnionSelectionRight, (EXY).injective.eq_iff]

@[simp] theorem auxiliaryUnionSelectionRight_inl (D : AuxiliaryHistoryBaseComponent X) :
    ¬ keepZ (EXY (.inl D)) := by
  simp [auxiliaryUnionSelectionRight, (EXY).injective.eq_iff]

private theorem auxiliaryUnionLower_right_selected (d : CylHistoryDefect LY) :
    keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylInterfaceLowerBaseObject LZ FZ (DXY (.inr d)))) ↔
    keep ((cylInterfaceBaseOverlapGraph LY FY).connectedComponentMk
      (cylInterfaceLowerBaseObject LY FY d)) := by
  rw [auxiliaryUnionLowerBaseObject_right, auxiliaryUnionBaseComponent_mk_right,
    auxiliaryUnionSelectionRight_inr]

private theorem auxiliaryUnionLower_left_excluded (d : CylHistoryDefect LX) :
    ¬ keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (cylInterfaceLowerBaseObject LZ FZ (DXY (.inl d)))) := by
  rw [auxiliaryUnionLowerBaseObject_left, auxiliaryUnionBaseComponent_mk_left]
  exact auxiliaryUnionSelectionRight_inl X Y h hS keep _

private theorem auxiliaryUnionOuter_retained_right (a : CylHistoryOuterDefect LY) :
    a.val ∈ cylInterfaceRetainedOuterDefects LZ FZ keepZ ↔
      a.val ∈ cylInterfaceRetainedOuterDefects LY FY keep := by
  simp only [cylInterfaceRetainedOuterDefects, Finset.mem_filter]
  have ha : a.val ∈ (LZ).outerDefects := Finset.mem_union_right _ a.2
  simp only [a.2, ha, true_and, exists_prop_of_true]
  exact auxiliaryUnionLower_right_selected X Y h hS keep (.inl a)

private theorem auxiliaryUnionOuter_not_retained_left (a : CylHistoryOuterDefect LX) :
    a.val ∉ cylInterfaceRetainedOuterDefects LZ FZ keepZ := by
  simp only [cylInterfaceRetainedOuterDefects, Finset.mem_filter]
  rintro ⟨_, ha, hkeep⟩
  exact auxiliaryUnionLower_left_excluded X Y h hS keep (.inl a) hkeep

/-- Restricting the merged first stage to a selection in the right history
recovers its original retained outer states. -/
theorem auxiliaryUnionRetainedOuter_right :
    cylInterfaceRetainedOuterDefects LZ FZ keepZ = cylInterfaceRetainedOuterDefects LY FY keep := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hd).1 with hdX | hdY
    · exact (auxiliaryUnionOuter_not_retained_left X Y h hS keep ⟨d, hdX⟩ hd).elim
    · exact (auxiliaryUnionOuter_retained_right X Y h hS keep ⟨d, hdY⟩).mp hd
  · intro hd
    exact (auxiliaryUnionOuter_retained_right X Y h hS keep
      ⟨d, (Finset.mem_filter.mp hd).1⟩).mpr hd

/-- The restricted intermediate surface is read directly from the selected right states. -/
theorem auxiliaryUnionRestrictedIntermediate_right :
    cylInterfaceRestrictedIntermediate LZ FZ keepZ =
      cylInterfaceRestrictedIntermediate LY FY keep := by
  funext c
  exact combineCylAxisDefectFamily_congr (auxiliaryUnionRetainedOuter_right X Y h hS keep)
    _ _ c

private theorem auxiliaryUnionInner_retained_right (a : CylHistoryInnerDefect LY) :
    (auxiliaryUnionInnerDefectRight X Y h hS (auxiliaryInner_active_of_mem Y a) a) ∈
        cylInterfaceRetainedInnerDefects LZ FZ keepZ ↔
      a.val ∈ cylInterfaceRetainedInnerDefects LY FY keep := by
  let hn := auxiliaryInner_active_of_mem Y a
  have ha : auxiliaryUnionInnerDefectRight X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inr ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact (auxiliaryRetainedInner_mem Z keepZ b).trans
    ((auxiliaryUnionLower_right_selected X Y h hS keep (.inr a)).trans
      (auxiliaryRetainedInner_mem Y keep a).symm)

private theorem auxiliaryUnionInner_not_retained_left (a : CylHistoryInnerDefect LX) :
    auxiliaryUnionInnerDefectLeft X Y h hS (auxiliaryInner_active_of_mem X a) a ∉
      cylInterfaceRetainedInnerDefects LZ FZ keepZ := by
  let hn := auxiliaryInner_active_of_mem X a
  have ha : auxiliaryUnionInnerDefectLeft X Y h hS hn a ∈ (LZ).innerDefects :=
    (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn _).mpr (Or.inl ⟨a, rfl⟩)
  let b : CylHistoryInnerDefect (Z).history.lower := ⟨_, ha⟩
  exact fun hmem => auxiliaryUnionLower_left_excluded X Y h hS keep (.inr a)
    ((auxiliaryRetainedInner_mem Z keepZ b).mp hmem)

/-- The restricted lower output of a union, read on a selection of the right history. -/
theorem auxiliaryUnionRestrictedOutput_right :
    cylInterfaceRestrictedOutput LZ FZ keepZ = cylInterfaceRestrictedOutput LY FY keep := by
  let F := cylInterfaceRetainedInnerDefects LY FY keep
  let G := cylInterfaceRetainedInnerDefects LZ FZ keepZ
  let original (d : ↥F) : CylHistoryInnerDefect LY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryUnionInner_retained_right X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ (LZ).innerDefects := (Finset.mem_filter.mp d.2).1
    have hn := auxiliaryInner_active_of_mem Z (⟨d.val, hd⟩ : CylHistoryInnerDefect LZ)
    rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn _).mp hd with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (auxiliaryUnionInner_not_retained_left X Y h hS keep a (ha.symm ▸ d.2)).elim
    · have hmem := (auxiliaryUnionInner_retained_right X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
  unfold cylInterfaceRestrictedOutput
  rw [auxiliaryUnionRestrictedIntermediate_right]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryUnionIntermediate X Y h) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

private theorem auxiliaryUnionVertical_retained_right (a : ↥FY) :
    auxiliaryUnionVerticalDefectRight X Y h hS a ∈
        cylInterfaceRetainedVerticalDefects (Z).history keepZ ↔
      a.val ∈ cylInterfaceRetainedVerticalDefects Y.history keep := by
  have ha : auxiliaryUnionVerticalDefectRight X Y h hS a ∈ FZ :=
    Finset.mem_union_right _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  refine (auxiliaryRetainedVertical_mem Z keepZ b).trans
    (Iff.trans ?_ (auxiliaryRetainedVertical_mem Y keep a).symm)
  change keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inr (.inr a)))) ↔ _
  rw [auxiliaryUnionBaseComponent_mk_right, auxiliaryUnionSelectionRight_inr]

private theorem auxiliaryUnionVertical_not_retained_left (a : ↥FX) :
    auxiliaryUnionVerticalDefectLeft X Y h hS a ∉
      cylInterfaceRetainedVerticalDefects (Z).history keepZ := by
  have ha : auxiliaryUnionVerticalDefectLeft X Y h hS a ∈ FZ :=
    Finset.mem_union_left _ ((cylRebasedFamily_mem_iff _ _).mpr ⟨a, rfl⟩)
  let b : ↥(Z).history.verticalDefects := ⟨_, ha⟩
  intro hmem
  have hkeep := (auxiliaryRetainedVertical_mem Z keepZ b).mp hmem
  change keepZ ((cylInterfaceBaseOverlapGraph LZ FZ).connectedComponentMk
      (OXY (.inl (.inr a)))) at hkeep
  rw [auxiliaryUnionBaseComponent_mk_left] at hkeep
  exact auxiliaryUnionSelectionRight_inl X Y h hS keep _ hkeep

/-- The restricted interface of a union recovers the selected interface of its right input. -/
theorem auxiliaryUnionRestrictedInterface_right :
    cylInterfaceRestrictedInterface (Z).history keepZ =
      cylInterfaceRestrictedInterface Y.history keep := by
  let F := cylInterfaceRetainedVerticalDefects Y.history keep
  let G := cylInterfaceRetainedVerticalDefects (Z).history keepZ
  let original (d : ↥F) : ↥FY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
  let f (d : ↥F) : ↥G :=
    ⟨_, (auxiliaryUnionVertical_retained_right X Y h hS keep (original d)).mpr d.2⟩
  have hf : Function.Surjective f := by
    intro d
    have hd : d.val ∈ FZ := (Finset.mem_filter.mp d.2).1
    rcases Finset.mem_union.mp hd with hdX | hdY
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdX
      exact (auxiliaryUnionVertical_not_retained_left X Y h hS keep a (ha.symm ▸ d.2)).elim
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff _ _).mp hdY
      have hmem := (auxiliaryUnionVertical_retained_right X Y h hS keep a).mp (ha.symm ▸ d.2)
      exact ⟨⟨a.val, hmem⟩, Subtype.ext ha⟩
  unfold cylInterfaceRestrictedInterface
  have hOutput : cylInterfaceRestrictedOutput (Z).history.lower (Z).history.verticalDefects keepZ =
      cylInterfaceRestrictedOutput LY FY keep :=
    auxiliaryUnionRestrictedOutput_right X Y h hS keep
  rw [hOutput]
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ f hf (fun _ => rfl)
  intro d c hd
  change cylSingleRebase d.val (auxiliaryUnionFinal X Y h hS) c = _
  rw [cylSingleRebase_apply, ite_eq_left hd]

end Right

end
end TiltedIsing.Impl.Interface
