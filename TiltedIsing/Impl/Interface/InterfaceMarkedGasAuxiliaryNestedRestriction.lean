-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionBase
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryRestriction
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Successive selections of auxiliary base components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Reindex a filter of an already selected finite family by the intersection
of its two selection predicates. -/
def finsetNestedFilterEquiv {A B : Type} {F : Finset A} {G : Finset B}
    {p : A → Prop} {q : B → Prop} [DecidablePred p] [DecidablePred q]
    {keep : ↥G → Prop} (e : ↥F ≃ {d : ↥G // keep d}) (pick : ↥G → Prop)
    (hp : ∀ a : ↥F, p a.val ↔ pick (e a).val)
    (hq : ∀ b : ↥G, q b.val ↔ keep b ∧ pick b) :
    ↥(F.filter p) ≃ ↥(G.filter q) :=
  (finsetFilterSubtypeEquiv F p (fun a => pick (e a).val) hp).trans
    ((e.subtypeEquiv (fun _ => Iff.rfl)).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter keep pick).trans
        (finsetFilterSubtypeEquiv G q (fun b => keep b ∧ pick b) hq).symm))

/-- The intersection of two selections on the same component carrier. -/
def auxiliaryIntersectSelection {A : Type} (keep pick : A → Prop) (a : A) : Prop :=
  keep a ∧ pick a

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
  (pick : AuxiliaryHistoryBaseComponent X → Prop)

local notation "Y" => auxiliaryRestrictedHistory X keep hS
local notation "LX" => X.history.lower
local notation "FX" => X.history.verticalDefects
local notation "LY" => auxiliaryRestrictedTwoStepHistory X keep hS
local notation "FY" => CylCompleteHistory.verticalDefects (AuxiliaryInterfaceHistory.history (auxiliaryRestrictedHistory X keep hS))
local notation "keepY" => auxiliaryRestrictedSelection X keep hS pick
local notation "keepBoth" => auxiliaryIntersectSelection keep pick
local notation "GX" => cylInterfaceBaseOverlapGraph LX FX
local notation "GY" => cylInterfaceBaseOverlapGraph LY FY

/-- The outer states in a second restriction are exactly those from the common selection. -/
def auxiliaryNestedOuterIndexEquiv :
    ↥(cylInterfaceRetainedOuterDefects LY FY keepY) ≃
      ↥(cylInterfaceRetainedOuterDefects LX FX keepBoth) := by
  unfold cylInterfaceRetainedOuterDefects
  refine finsetNestedFilterEquiv (auxiliaryRestrictedOuterIndexEquiv X keep)
    (fun a => pick ((GX).connectedComponentMk (cylInterfaceLowerBaseObject LX FX (.inl a)))) ?_ ?_
  · intro a
    simp only [a.2, exists_prop_of_true, auxiliaryRestrictedSelection,
      auxiliaryRestrictedBaseComponent_mk, auxiliaryRestrictedLowerBaseObject]
    rfl
  · intro b
    simp only [b.2, exists_prop_of_true, auxiliaryRetainLowerComponent, cylInterfaceLowerBaseObject,
      auxiliaryIntersectSelection]

/-- The inner states in a second restriction are indexed by the original states kept twice. -/
def auxiliaryNestedInnerIndexEquiv :
    ↥(cylInterfaceRetainedInnerDefects LY FY keepY) ≃
      ↥(cylInterfaceRetainedInnerDefects LX FX keepBoth) := by
  unfold cylInterfaceRetainedInnerDefects
  refine finsetNestedFilterEquiv (auxiliaryRestrictedInnerIndexEquiv X keep hS)
    (fun a => pick ((GX).connectedComponentMk (cylInterfaceLowerBaseObject LX FX (.inr a)))) ?_ ?_
  · intro a
    simp only [a.2, exists_prop_of_true, auxiliaryRestrictedSelection,
      auxiliaryRestrictedBaseComponent_mk, auxiliaryRestrictedLowerBaseObject]
    rfl
  · intro b
    simp only [b.2, exists_prop_of_true, auxiliaryRetainLowerComponent, cylInterfaceLowerBaseObject,
      auxiliaryIntersectSelection]

/-- The vertical states in a second restriction are indexed by the original states kept twice. -/
def auxiliaryNestedVerticalIndexEquiv :
    ↥(cylInterfaceRetainedVerticalDefects (Y).history keepY) ≃
      ↥(cylInterfaceRetainedVerticalDefects X.history keepBoth) := by
  unfold cylInterfaceRetainedVerticalDefects
  refine finsetNestedFilterEquiv (auxiliaryRestrictedVerticalIndexEquiv X keep hS)
    (fun a => pick ((GX).connectedComponentMk (.inr a))) ?_ ?_
  · intro a
    simp only [a.2, exists_prop_of_true, auxiliaryRestrictedSelection]
    rfl
  · intro b
    simp only [b.2, exists_prop_of_true, auxiliaryIntersectSelection]

/-- Successive selections produce the same intermediate as their intersection. -/
theorem auxiliaryRestrictedIntermediate_nested :
    cylInterfaceRestrictedIntermediate LY FY keepY =
      cylInterfaceRestrictedIntermediate LX FX keepBoth := by
  let e := auxiliaryNestedOuterIndexEquiv X keep hS pick
  have he (d : ↥(cylInterfaceRetainedOuterDefects LY FY keepY)) : (e d).val = d.val := rfl
  have hf : cylInterfaceRetainedOuterDefects LY FY keepY =
      cylInterfaceRetainedOuterDefects LX FX keepBoth := by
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
theorem auxiliaryRestrictedOutput_nested :
    cylInterfaceRestrictedOutput LY FY keepY = cylInterfaceRestrictedOutput LX FX keepBoth := by
  let e := auxiliaryNestedInnerIndexEquiv X keep hS pick
  unfold cylInterfaceRestrictedOutput
  rw [auxiliaryRestrictedIntermediate_nested]
  symm
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ e e.surjective
  · intro d
    let a : CylHistoryInnerDefect LY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact (auxiliaryRestrictedInnerIndex_on_support X keep hS a).1.symm
  · intro d c hc
    let a : CylHistoryInnerDefect LY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact ((auxiliaryRestrictedInnerIndex_on_support X keep hS a).2 c hc).symm

/-- Successive selections produce the same interface as their intersection. -/
theorem auxiliaryRestrictedInterface_nested :
    cylInterfaceRestrictedInterface (Y).history keepY =
      cylInterfaceRestrictedInterface X.history keepBoth := by
  let e := auxiliaryNestedVerticalIndexEquiv X keep hS pick
  unfold cylInterfaceRestrictedInterface
  have hOut : cylInterfaceRestrictedOutput (Y).history.lower (Y).history.verticalDefects keepY =
      cylInterfaceRestrictedOutput LX FX keepBoth :=
    auxiliaryRestrictedOutput_nested X keep hS pick
  rw [hOut]
  symm
  apply rebaseCylAxisDefectPatch_congr_on_support _ _ e e.surjective
  · intro d
    let a : ↥FY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact (auxiliaryRestrictedVerticalIndex_on_support X keep hS a).1.symm
  · intro d c hc
    let a : ↥FY := ⟨d.val, (Finset.mem_filter.mp d.2).1⟩
    exact ((auxiliaryRestrictedVerticalIndex_on_support X keep hS a).2 c hc).symm

end
end TiltedIsing.Impl.Interface
