-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRetainedFootprint
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInducedComponents
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive

/-! # Defect indices of a restricted auxiliary history -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Rebasing a separated family on a new reference keeps its state indices.
The nonempty supports recover the original indices. -/
def cylRebasedFamilyEquiv {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}
    {i : Fin 3} {a b : Cube → Bool} {F : Finset (CylAxisDefect P i a)}
    (hF : CylAxisDefectFamilySeparated F) (hn : ∀ d : ↥F, d.val.support.Nonempty)
    (f : ↥F → CylAxisDefect P i b) (hs : ∀ d, (f d).support = d.val.support) :
    ↥F ≃ ↥(cylRebasedFamily F f) :=
  Equiv.ofBijective (fun d => ⟨f d, (cylRebasedFamily_mem_iff f _).mpr ⟨d, rfl⟩⟩) (by
    constructor
    · intro d e he
      apply Subtype.ext
      by_contra hne
      obtain ⟨v, hv⟩ := hn d
      have hde : d.val.support = e.val.support :=
        (hs d).symm.trans ((congrArg (fun k : ↥(cylRebasedFamily F f) => k.val.support) he).trans (hs e))
      exact hF d.val d.2 e.val e.2 hne v hv v (hde ▸ hv) (Or.inl rfl)
    · intro e
      obtain ⟨d, hd⟩ := (cylRebasedFamily_mem_iff f e.val).mp e.2
      exact ⟨d, Subtype.ext hd⟩)

/-- A filtered finite index is an original index with the filter property. -/
def finsetFilterSubtypeEquiv {V : Type} (F : Finset V) (p : V → Prop) [DecidablePred p]
    (keep : ↥F → Prop) (hp : ∀ d : ↥F, p d.val ↔ keep d) :
    ↥(F.filter p) ≃ {d : ↥F // keep d} where
  toFun d := ⟨⟨d.val, (Finset.mem_filter.mp d.2).1⟩,
    (hp _).mp (Finset.mem_filter.mp d.2).2⟩
  invFun d := ⟨d.val.val, Finset.mem_filter.mpr ⟨d.val.2, (hp _).mpr d.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Y" => auxiliaryRestrictedHistory X keep hS
local notation "LX" => X.history.lower
local notation "FX" => X.history.verticalDefects
local notation "GO" => cylInterfaceRetainedOuterDefects LX FX keep
local notation "GI" => cylInterfaceRetainedInnerDefects LX FX keep
local notation "GV" => cylInterfaceRetainedVerticalDefects X.history keep
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- A lower component is retained when its base overlap component is selected. -/
def auxiliaryRetainLowerComponent (C : (cylHistoryOverlapGraph LX).ConnectedComponent) : Prop :=
  keep ((cylInterfaceBaseOverlapGraph LX FX).connectedComponentMk (.inl C))

local notation "keepLower" => auxiliaryRetainLowerComponent X keep

/-- Restriction retains exactly the selected outer defects with their original indices. -/
def auxiliaryRestrictedOuterIndexEquiv :
    ↥GO ≃ {d : CylHistoryOuterDefect LX // keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk (.inl d))} := by
  unfold cylInterfaceRetainedOuterDefects
  refine finsetFilterSubtypeEquiv _ _ _ (fun d => ?_)
  simp [auxiliaryRetainLowerComponent, cylInterfaceLowerBaseObject, d.2]

/-- The original indices of the selected inner defects. -/
def auxiliarySelectedInnerIndexEquiv :
    ↥GI ≃ {d : CylHistoryInnerDefect LX // keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk (.inr d))} := by
  unfold cylInterfaceRetainedInnerDefects
  refine finsetFilterSubtypeEquiv _ _ _ (fun d => ?_)
  simp [auxiliaryRetainLowerComponent, cylInterfaceLowerBaseObject, d.2]

/-- The original indices of the selected vertical defects. -/
def auxiliarySelectedVerticalIndexEquiv :
    ↥GV ≃ {d : ↥FX // keep ((cylInterfaceBaseOverlapGraph LX FX).connectedComponentMk (.inr d))} := by
  unfold cylInterfaceRetainedVerticalDefects
  refine finsetFilterSubtypeEquiv _ _ _ (fun d => ?_)
  simp [d.2]

/-- The rebase of all selected inner defects maps bijectively onto the restricted inner family. -/
def auxiliaryRestrictedInnerRebaseEquiv (hn : N₁ ≠ 0) :
    ↥GI ≃ ↥(cylRebasedFamily GI (auxiliaryRestrictedInnerDefect X keep hS hn)) :=
  cylRebasedFamilyEquiv (cylInterfaceRetainedInnerDefects_separated LX FX keep)
    (fun d => (LX).innerSupportsNonempty d.val (Finset.mem_filter.mp d.2).1) _ (fun _ => rfl)

/-- The rebase of all selected vertical defects maps bijectively onto the restricted vertical family. -/
def auxiliaryRestrictedVerticalRebaseEquiv :
    ↥GV ≃ ↥(Y).history.verticalDefects :=
  cylRebasedFamilyEquiv (cylInterfaceRetainedVerticalDefects_separated X.history keep)
    (fun d => X.history.verticalNonempty d.val (Finset.mem_filter.mp d.2).1) _ (fun _ => rfl)

/-- A restricted inner defect has the index of exactly one original retained inner defect. -/
def auxiliaryRestrictedInnerIndexEquiv :
    CylHistoryInnerDefect (Y).history.lower ≃
      {d : CylHistoryInnerDefect LX // keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk (.inr d))} := by
  by_cases hn : N₁ ≠ 0
  · exact (Equiv.subtypeEquivRight (fun d => by
      change d ∈ auxiliaryRestrictedInnerFamily X keep hS ↔ _
      rw [auxiliaryRestrictedInnerFamily, dite_eq_left hn]
      exact Iff.rfl)).trans
        ((auxiliaryRestrictedInnerRebaseEquiv X keep hS hn).symm.trans (auxiliarySelectedInnerIndexEquiv X keep))
  · have hEmpty : (Y).history.lower.innerDefects = ∅ := dite_eq_right hn
    haveI : IsEmpty (CylHistoryInnerDefect (Y).history.lower) :=
      ⟨fun d => Finset.notMem_empty d.val (hEmpty ▸ d.2)⟩
    haveI : IsEmpty {d : CylHistoryInnerDefect LX //
        keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk (.inr d))} :=
      ⟨fun d => by
        have he := (auxiliaryHistory_inactiveDefects X).2 (not_ne_iff.mp hn)
        exact Finset.notMem_empty d.val.val (he ▸ d.val.2)⟩
    exact Equiv.equivOfIsEmpty _ _

/-- The restricted lower defect carrier is the induced lower graph's vertex carrier. -/
def auxiliaryRestrictedLowerIndexEquiv :
    CylHistoryDefect (Y).history.lower ≃
      {d : CylHistoryDefect LX // keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk d)} :=
  (Equiv.sumCongr (auxiliaryRestrictedOuterIndexEquiv X keep)
    (auxiliaryRestrictedInnerIndexEquiv X keep hS)).trans
      (Equiv.subtypeSum (p := fun d => keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk d))).symm

/-- The indexed restricted inner defect corresponding to an original kept state has the
same carried footprint, including the faces inherited from outer states. -/
theorem auxiliaryRestrictedInnerIndex_carriedFootprint
    (d : CylHistoryInnerDefect (Y).history.lower) :
    cylHistoryCarriedFootprint (Y).history.lower d =
      cylHistoryCarriedFootprint LX (auxiliaryRestrictedInnerIndexEquiv X keep hS d).val := by
  have hn : N₁ ≠ 0 := by
    intro hz
    have he : (Y).history.lower.innerDefects = ∅ := dite_eq_right (not_ne_iff.mpr hz)
    exact Finset.notMem_empty d.val (he ▸ d.2)
  have hd := d.2
  change d.val ∈ auxiliaryRestrictedInnerFamily X keep hS at hd
  rw [auxiliaryRestrictedInnerFamily, dite_eq_left hn] at hd
  let a := (auxiliaryRestrictedInnerRebaseEquiv X keep hS hn).symm ⟨d.val, hd⟩
  have ha := congrArg Subtype.val ((auxiliaryRestrictedInnerRebaseEquiv X keep hS hn).apply_symm_apply
    (⟨d.val, hd⟩ : ↥(cylRebasedFamily GI (auxiliaryRestrictedInnerDefect X keep hS hn))))
  change auxiliaryRestrictedInnerDefect X keep hS hn a = d.val at ha
  have hm : auxiliaryRestrictedInnerDefect X keep hS hn a ∈ (Y).history.lower.innerDefects :=
    ha.symm ▸ d.2
  have hindex : (auxiliaryRestrictedInnerIndexEquiv X keep hS d).val =
      ⟨a.val, (Finset.mem_filter.mp a.2).1⟩ := by
    unfold auxiliaryRestrictedInnerIndexEquiv
    rw [dite_eq_left hn]
    rfl
  rw [hindex, ← auxiliarySelected_innerCarriedFootprint_eq X keep hS hn a hm]
  exact congrArg (cylHistoryCarriedFootprint (Y).history.lower) (Subtype.ext ha.symm)

/-- The original and restricted inner states have the same support and read the
same configuration there. -/
theorem auxiliaryRestrictedInnerIndex_on_support
    (d : CylHistoryInnerDefect (Y).history.lower) :
    let a := (auxiliaryRestrictedInnerIndexEquiv X keep hS d).val.val
    d.val.support = a.support ∧
      ∀ c, axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.val.support →
        d.val.configuration c = a.configuration c := by
  have hn : N₁ ≠ 0 := by
    intro hz
    have he : (Y).history.lower.innerDefects = ∅ := dite_eq_right (not_ne_iff.mpr hz)
    exact Finset.notMem_empty d.val (he ▸ d.2)
  have hd := d.2
  change d.val ∈ auxiliaryRestrictedInnerFamily X keep hS at hd
  rw [auxiliaryRestrictedInnerFamily, dite_eq_left hn] at hd
  let a := (auxiliaryRestrictedInnerRebaseEquiv X keep hS hn).symm ⟨d.val, hd⟩
  have ha := congrArg Subtype.val ((auxiliaryRestrictedInnerRebaseEquiv X keep hS hn).apply_symm_apply
    (⟨d.val, hd⟩ : ↥(cylRebasedFamily GI (auxiliaryRestrictedInnerDefect X keep hS hn))))
  change auxiliaryRestrictedInnerDefect X keep hS hn a = d.val at ha
  have hindex : (auxiliaryRestrictedInnerIndexEquiv X keep hS d).val.val = a.val := by
    unfold auxiliaryRestrictedInnerIndexEquiv
    rw [dite_eq_left hn]
    rfl
  dsimp only
  rw [hindex, ← ha]
  refine ⟨rfl, fun c hc => ?_⟩
  change cylSingleRebase a.val _ c = _
  rw [cylSingleRebase_apply]
  exact ite_eq_left (show axisPlanePoint 1 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 a.val.support from hc)

/-- Each retained lower state carries its original reference footprint. -/
theorem auxiliaryRestrictedLowerIndex_footprint (d : CylHistoryDefect (Y).history.lower) :
    cylHistoryAssignedFootprint (Y).history.lower d =
      cylHistoryAssignedFootprint LX (auxiliaryRestrictedLowerIndexEquiv X keep hS d).val := by
  rcases d with d | d
  · rfl
  · exact auxiliaryRestrictedInnerIndex_carriedFootprint X keep hS d

/-- The actual lower overlap graph after deletion is induced on exactly the
vertices of the retained lower components. -/
def auxiliaryRestrictedLowerGraphIso :
    cylHistoryOverlapGraph (Y).history.lower ≃g
      (cylHistoryOverlapGraph LX).induce
        {d | keepLower ((cylHistoryOverlapGraph LX).connectedComponentMk d)} where
  toEquiv := auxiliaryRestrictedLowerIndexEquiv X keep hS
  map_rel_iff' := by
    let e := auxiliaryRestrictedLowerIndexEquiv X keep hS
    intro d e'
    change (((e d).val ≠ (e e').val) ∧
        (cylHistoryAssignedFootprint LX (e d).val ∩
          cylHistoryAssignedFootprint LX (e e').val).Nonempty) ↔
      (d ≠ e' ∧ (cylHistoryAssignedFootprint (Y).history.lower d ∩
          cylHistoryAssignedFootprint (Y).history.lower e').Nonempty)
    rw [← auxiliaryRestrictedLowerIndex_footprint X keep hS d,
      ← auxiliaryRestrictedLowerIndex_footprint X keep hS e']
    exact and_congr (not_congr ((Subtype.val_injective.comp e.injective).eq_iff)) Iff.rfl

/-- The lower components of the restricted history are exactly the retained original ones. -/
def auxiliaryRestrictedLowerComponentEquiv :
    (cylHistoryOverlapGraph (Y).history.lower).ConnectedComponent ≃
      {C : (cylHistoryOverlapGraph LX).ConnectedComponent // keepLower C} :=
  (auxiliaryRestrictedLowerGraphIso X keep hS).connectedComponentEquiv.trans
    (inducedKeptComponentsEquiv _ _)

end
end TiltedIsing.Impl.Interface
