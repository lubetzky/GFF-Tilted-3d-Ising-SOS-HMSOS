-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Assigned footprint of an inner state under binary insertion

See the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. The merged reference agrees on its collar
and no outer state from the other window can create a face there.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem cylHistoryFaceCarrier_eq_of_no_foreign_creators
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {A B Z : CylTwoStepHistory P φ hφ}
    (hOuter : Z.outerDefects = A.outerDefects ∪ B.outerDefects)
    (q : OrientedReferenceFace)
    (hFace : q ∈ orientedReferenceFaces Z.intermediate ↔ q ∈ orientedReferenceFaces B.intermediate)
    (hNo : ∀ a : CylHistoryOuterDefect A, q ∉ cylAxisDefectAddedFaces a.val) :
    cylHistoryFaceCarrier Z q = cylHistoryFaceCarrier B q := by
  ext r
  constructor
  · rintro (hr | ⟨a, ha, har⟩)
    · exact Or.inl ⟨hr.1, hFace.mp hr.2.1, hr.2.2⟩
    · have hm : a.val ∈ A.outerDefects ∪ B.outerDefects := hOuter ▸ a.2
      rcases Finset.mem_union.mp hm with haA | haB
      · exact (hNo ⟨a.val, haA⟩ ha).elim
      · exact Or.inr ⟨⟨a.val, haB⟩, ha, har⟩
  · rintro (hr | ⟨a, ha, har⟩)
    · exact Or.inl ⟨hr.1, hFace.mpr hr.2.1, hr.2.2⟩
    · exact Or.inr ⟨⟨a.val, hOuter.symm ▸ Finset.mem_union_right _ a.2⟩, ha, har⟩

private theorem cylHistoryCarriedFootprint_eq_of_neighborhood_eq
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {A B : CylTwoStepHistory P φ hφ}
    (a : CylHistoryInnerDefect A) (b : CylHistoryInnerDefect B)
    (hSupp : a.val.support = b.val.support)
    (hLocal : ∀ c, axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift P 1 b.val.support) →
      A.intermediate c = B.intermediate c)
    (hCarrier : ∀ q ∈ cylHistoryInnerFootprint B b, cylHistoryFaceCarrier A q = cylHistoryFaceCarrier B q) :
    cylHistoryCarriedFootprint A a = cylHistoryCarriedFootprint B b := by
  have he : cylHistoryInnerFootprint A a = cylHistoryInnerFootprint B b := by
    unfold cylHistoryInnerFootprint
    rw [hSupp]
    ext q
    constructor
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (hLocal _ hq.2.1)
        (hLocal _ hq.2.2)).mp hq.1, hq.2⟩
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (hLocal _ hq.2.1)
        (hLocal _ hq.2.2)).mpr hq.1, hq.2⟩
  ext r
  simp only [cylHistoryCarriedFootprint, he, Set.mem_iUnion]
  exact exists_congr fun q => exists_congr fun hq => by rw [hCarrier q hq]

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryUnionIntermediate X Y h
local notation "H" => auxiliaryUnionTwoStepHistory X Y h hS
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

include h in
private theorem auxiliaryForeignOuter_cannot_create_innerFace
    (d : CylHistoryInnerDefect Y.history.lower)
    (q : OrientedReferenceFace) (hq : q ∈ cylHistoryInnerFootprint Y.history.lower d)
    (a : CylHistoryOuterDefect X.history.lower) :
    q ∉ cylAxisDefectAddedFaces a.val := by
  rintro ⟨ha, hNo⟩
  have read (c : Cube) (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
      a.val.configuration c = ref c := by
    by_contra hn
    have hm := cyl_patch_changed_spin_of_member _ X.history.lower.outerSeparated a.val a.2 c hn
    rw [← X.history.lower.intermediateIsPatch] at hm
    exact hm (auxiliaryInnerCollar_foreign_intermediate_eq X Y h d c hc)
  exact hNo ((orientedReferenceFaces_mem_congr _ _ q (read _ hq.2.1) (read _ hq.2.2)).mp ha)

include hS in
/-- Each face used by an inner state from the second history retains its entire
carrier after binary reassembly. -/
theorem auxiliaryUnion_innerCarrier_eq_right
    (d : CylHistoryInnerDefect Y.history.lower) (q : OrientedReferenceFace)
    (hq : q ∈ cylHistoryInnerFootprint Y.history.lower d) :
    cylHistoryFaceCarrier H q = cylHistoryFaceCarrier Y.history.lower q := by
  have he (c : Cube) (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
      T c = Y.history.lower.intermediate c :=
    auxiliaryOuterUnion_intermediate_eq_at_innerCollar X Y h d c hc
  have hface := orientedReferenceFaces_mem_congr T Y.history.lower.intermediate q
    (he _ hq.2.1) (he _ hq.2.2)
  exact cylHistoryFaceCarrier_eq_of_no_foreign_creators rfl q hface
    (auxiliaryForeignOuter_cannot_create_innerFace X Y h d q hq)

include hS in
/-- Each face used by an inner state from the first history retains its entire
carrier after binary reassembly. -/
theorem auxiliaryUnion_innerCarrier_eq_left
    (d : CylHistoryInnerDefect X.history.lower) (q : OrientedReferenceFace)
    (hq : q ∈ cylHistoryInnerFootprint X.history.lower d) :
    cylHistoryFaceCarrier H q = cylHistoryFaceCarrier X.history.lower q := by
  have he (c : Cube) (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
      T c = X.history.lower.intermediate c :=
    (congrFun (auxiliaryUnionIntermediate_swap X Y h) c).trans
      (auxiliaryOuterUnion_intermediate_eq_at_innerCollar Y X h.symm d c hc)
  have hface := orientedReferenceFaces_mem_congr T X.history.lower.intermediate q
    (he _ hq.2.1) (he _ hq.2.2)
  have hUnion : (H).outerDefects = Y.history.lower.outerDefects ∪ X.history.lower.outerDefects :=
    Finset.union_comm _ _
  exact cylHistoryFaceCarrier_eq_of_no_foreign_creators hUnion q hface
    (auxiliaryForeignOuter_cannot_create_innerFace Y X h.symm d q hq)

/-- The carried footprint of an actual inner state is unchanged when that state
is rebased into the merged lower history. -/
theorem auxiliaryUnion_innerCarriedFootprint_eq_right (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect Y.history.lower)
    (hd : auxiliaryUnionInnerDefectRight X Y h hS hN d ∈ (H).innerDefects) :
    cylHistoryCarriedFootprint H ⟨_, hd⟩ = cylHistoryCarriedFootprint Y.history.lower d := by
  exact cylHistoryCarriedFootprint_eq_of_neighborhood_eq ⟨_, hd⟩ d rfl
    (auxiliaryOuterUnion_intermediate_eq_at_innerCollar X Y h d)
    (auxiliaryUnion_innerCarrier_eq_right X Y h hS d)

/-- A rebased inner state from the first history has the same carried footprint. -/
theorem auxiliaryUnion_innerCarriedFootprint_eq_left (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect X.history.lower)
    (hd : auxiliaryUnionInnerDefectLeft X Y h hS hN d ∈ (H).innerDefects) :
    cylHistoryCarriedFootprint H ⟨_, hd⟩ = cylHistoryCarriedFootprint X.history.lower d := by
  apply cylHistoryCarriedFootprint_eq_of_neighborhood_eq ⟨_, hd⟩ d rfl
  · intro c hc
    exact (congrFun (auxiliaryUnionIntermediate_swap X Y h) c).trans
      (auxiliaryOuterUnion_intermediate_eq_at_innerCollar Y X h.symm d c hc)
  · exact auxiliaryUnion_innerCarrier_eq_left X Y h hS d

end
end TiltedIsing.Impl.Interface
