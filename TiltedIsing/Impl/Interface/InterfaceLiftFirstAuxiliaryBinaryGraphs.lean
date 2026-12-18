-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBinaryHistory
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryLowerComponents
public import Mathlib.Combinatorics.SimpleGraph.Sum
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Overlap graphs of two independently inserted lift-first histories

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. Every carried face retains its
same-lift edge selection and the same creators on the matching cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem face_columns_in_periodicCollar
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
    {σ : Cube → Bool} {D : Set (CylAxisSquareTorus P i)} {q : OrientedReferenceFace}
    (hq : q ∈ cylLiftFirstFaces P i σ D) :
    axisPlanePoint i q.1.1 ∈ nbhd2 (cylAxisSupportLift P i D) ∧
      axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ nbhd2 (cylAxisSupportLift P i D) := by
  obtain ⟨a, _, hf⟩ := Set.mem_iUnion₂.mp hq
  have hs : nbhd2 (cylLiftedSupportComponent P i D a) ⊆ nbhd2 (cylAxisSupportLift P i D) :=
    nbhd2_mono_of_subset fun _ hx => hx.1
  exact ⟨hs hf.2.1, hs hf.2.2⟩

private theorem footprint_eq_of_referenceReadout
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {σ τ : Cube → Bool}
    (D : Set (CylAxisSquareTorus P i))
    (hLocal : ∀ c, axisPlanePoint i c ∈ nbhd2 (cylAxisSupportLift P i D) → σ c = τ c) :
    cylLiftFirstFaces P i σ D = cylLiftFirstFaces P i τ D := by
  ext q
  have local_iff (a : Square) :
      q ∈ cylLiftFirstComponentFaces P i σ D a ↔ q ∈ cylLiftFirstComponentFaces P i τ D a := by
    have hs : nbhd2 (cylLiftedSupportComponent P i D a) ⊆ nbhd2 (cylAxisSupportLift P i D) :=
      nbhd2_mono_of_subset fun _ hx => hx.1
    constructor
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (hLocal _ (hs hq.2.1))
        (hLocal _ (hs hq.2.2))).mp hq.1, hq.2⟩
    · intro hq
      exact ⟨(orientedReferenceFaces_mem_congr _ _ q (hLocal _ (hs hq.2.1))
        (hLocal _ (hs hq.2.2))).mpr hq.1, hq.2⟩
  change (q ∈ ⋃ a ∈ cylAxisSupportLift P i D, cylLiftFirstComponentFaces P i σ D a) ↔
    (q ∈ ⋃ a ∈ cylAxisSupportLift P i D, cylLiftFirstComponentFaces P i τ D a)
  simp only [Set.mem_iUnion, local_iff]

section Carriers

private theorem cylLiftFirstHistoryFaceCarrier_eq_of_no_foreign_creators
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {A B Z : CylTwoStepHistory P φ hφ}
    (hOuter : Z.outerDefects = A.outerDefects ∪ B.outerDefects)
    (q : OrientedReferenceFace)
    (hFace : q ∈ orientedReferenceFaces Z.intermediate ↔ q ∈ orientedReferenceFaces B.intermediate)
    (hNo : ∀ a : CylHistoryOuterDefect A, q ∉ cylAxisDefectAddedFaces a.val) :
    cylLiftFirstHistoryFaceCarrier Z q = cylLiftFirstHistoryFaceCarrier B q := by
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

private theorem cylLiftFirstHistoryCarriedFootprint_eq_of_neighborhood_eq
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {A B : CylTwoStepHistory P φ hφ}
    (a : CylHistoryInnerDefect A) (b : CylHistoryInnerDefect B)
    (hSupp : a.val.support = b.val.support)
    (hLocal : ∀ c, axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift P 1 b.val.support) →
      A.intermediate c = B.intermediate c)
    (hCarrier : ∀ q ∈ cylLiftFirstHistoryInnerFootprint B b, cylLiftFirstHistoryFaceCarrier A q = cylLiftFirstHistoryFaceCarrier B q) :
    cylLiftFirstHistoryCarriedFootprint A a = cylLiftFirstHistoryCarriedFootprint B b := by
  have he : cylLiftFirstHistoryInnerFootprint A a = cylLiftFirstHistoryInnerFootprint B b := by
    unfold cylLiftFirstHistoryInnerFootprint
    rw [hSupp]
    exact footprint_eq_of_referenceReadout _ hLocal
  ext r
  simp only [cylLiftFirstHistoryCarriedFootprint, he, Set.mem_iUnion]
  exact exists_congr fun q => exists_congr fun hq => by rw [hCarrier q hq]

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryLiftFirstUnionIntermediate X Y h
local notation "H" => auxiliaryLiftFirstUnionTwoStepHistory X Y h hS
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

include h in
private theorem auxiliaryLiftFirstForeignOuter_cannot_create_innerFace
    (d : CylHistoryInnerDefect Y.history.lower)
    (q : OrientedReferenceFace) (hq : q ∈ cylLiftFirstHistoryInnerFootprint Y.history.lower d)
    (a : CylHistoryOuterDefect X.history.lower) :
    q ∉ cylAxisDefectAddedFaces a.val := by
  rintro ⟨ha, hNo⟩
  have read (c : Cube) (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
      a.val.configuration c = ref c := by
    by_contra hn
    have hm := cyl_patch_changed_spin_of_member _ X.history.lower.outerSeparated a.val a.2 c hn
    rw [← X.history.lower.intermediateIsPatch] at hm
    exact hm (auxiliaryLiftFirstInnerCollar_foreign_intermediate_eq X Y h d c hc)
  exact hNo ((orientedReferenceFaces_mem_congr _ _ q (read _ (face_columns_in_periodicCollar hq).1)
    (read _ (face_columns_in_periodicCollar hq).2)).mp ha)

include hS in
/-- Each face used by an inner state from the second history retains its entire
carrier after binary reassembly. -/
theorem auxiliaryLiftFirstUnion_innerCarrier_eq_right
    (d : CylHistoryInnerDefect Y.history.lower) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryInnerFootprint Y.history.lower d) :
    cylLiftFirstHistoryFaceCarrier H q = cylLiftFirstHistoryFaceCarrier Y.history.lower q := by
  have he (c : Cube) (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
      T c = Y.history.lower.intermediate c :=
    auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar X Y h d c hc
  have hface := orientedReferenceFaces_mem_congr T Y.history.lower.intermediate q
    (he _ (face_columns_in_periodicCollar hq).1) (he _ (face_columns_in_periodicCollar hq).2)
  exact cylLiftFirstHistoryFaceCarrier_eq_of_no_foreign_creators rfl q hface
    (auxiliaryLiftFirstForeignOuter_cannot_create_innerFace X Y h d q hq)

include hS in
/-- Each face used by an inner state from the first history retains its entire
carrier after binary reassembly. -/
theorem auxiliaryLiftFirstUnion_innerCarrier_eq_left
    (d : CylHistoryInnerDefect X.history.lower) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryInnerFootprint X.history.lower d) :
    cylLiftFirstHistoryFaceCarrier H q = cylLiftFirstHistoryFaceCarrier X.history.lower q := by
  have he (c : Cube) (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
      T c = X.history.lower.intermediate c :=
    (congrFun (auxiliaryLiftFirstUnionIntermediate_swap X Y h) c).trans
      (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar Y X h.symm d c hc)
  have hface := orientedReferenceFaces_mem_congr T X.history.lower.intermediate q
    (he _ (face_columns_in_periodicCollar hq).1) (he _ (face_columns_in_periodicCollar hq).2)
  have hUnion : (H).outerDefects = Y.history.lower.outerDefects ∪ X.history.lower.outerDefects :=
    Finset.union_comm _ _
  exact cylLiftFirstHistoryFaceCarrier_eq_of_no_foreign_creators hUnion q hface
    (auxiliaryLiftFirstForeignOuter_cannot_create_innerFace Y X h.symm d q hq)

/-- The carried footprint of an actual inner state is unchanged when that state
is rebased into the merged lower history. -/
theorem auxiliaryLiftFirstUnion_innerCarriedFootprint_eq_right (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect Y.history.lower)
    (hd : auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN d ∈ (H).innerDefects) :
    cylLiftFirstHistoryCarriedFootprint H ⟨_, hd⟩ = cylLiftFirstHistoryCarriedFootprint Y.history.lower d := by
  exact cylLiftFirstHistoryCarriedFootprint_eq_of_neighborhood_eq ⟨_, hd⟩ d rfl
    (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar X Y h d)
    (auxiliaryLiftFirstUnion_innerCarrier_eq_right X Y h hS d)

/-- A rebased inner state from the first history has the same carried footprint. -/
theorem auxiliaryLiftFirstUnion_innerCarriedFootprint_eq_left (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect X.history.lower)
    (hd : auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hN d ∈ (H).innerDefects) :
    cylLiftFirstHistoryCarriedFootprint H ⟨_, hd⟩ = cylLiftFirstHistoryCarriedFootprint X.history.lower d := by
  apply cylLiftFirstHistoryCarriedFootprint_eq_of_neighborhood_eq ⟨_, hd⟩ d rfl
  · intro c hc
    exact (congrFun (auxiliaryLiftFirstUnionIntermediate_swap X Y h) c).trans
      (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar Y X h.symm d c hc)
  · exact auxiliaryLiftFirstUnion_innerCarrier_eq_left X Y h hS d

end Carriers

section Lower

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => auxiliaryLiftFirstUnionTwoStepHistory X Y h hS
local notation "Lₓ" => X.history.lower
local notation "Lᵧ" => Y.history.lower
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- A genuine inner defect can occur only when the inner sorting direction is active. -/
theorem auxiliaryLiftFirstInner_active_of_mem
    (a : CylHistoryInnerDefect Lₓ) : N₁ ≠ 0 := by
  intro hz
  have hm : (Lₓ).innerDefects.Nonempty := ⟨a.val, a.2⟩
  rw [(auxiliaryHistory_inactiveDefects X).2 hz] at hm
  exact Finset.not_nonempty_empty hm

/-- Inclusion of lower states of the first history in the merged history. -/
def auxiliaryLiftFirstUnionLowerDefectLeft : CylHistoryDefect Lₓ → CylHistoryDefect H
  | .inl a => .inl ⟨a.val, Finset.mem_union_left _ a.2⟩
  | .inr a => .inr ⟨auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS (auxiliaryLiftFirstInner_active_of_mem X a) a,
    (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS (auxiliaryLiftFirstInner_active_of_mem X a) _).mpr
      (Or.inl ⟨a, rfl⟩)⟩

/-- Inclusion of lower states of the second history in the merged history. -/
def auxiliaryLiftFirstUnionLowerDefectRight : CylHistoryDefect Lᵧ → CylHistoryDefect H
  | .inl a => .inl ⟨a.val, Finset.mem_union_right _ a.2⟩
  | .inr a => .inr ⟨auxiliaryLiftFirstUnionInnerDefectRight X Y h hS (auxiliaryLiftFirstInner_active_of_mem Y a) a,
    (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS (auxiliaryLiftFirstInner_active_of_mem Y a) _).mpr
      (Or.inr ⟨a, rfl⟩)⟩

private theorem cylAxisDefect_eq_of_separated_support_eq
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {τ : Cube → Bool}
    {G : Finset (CylAxisDefect P i τ)} (hG : CylAxisDefectFamilySeparated G)
    (a b : ↥G) (hne : a.val.support.Nonempty) (hs : a.val.support = b.val.support) : a = b := by
  apply Subtype.ext
  by_contra h
  obtain ⟨x, hx⟩ := hne
  exact hG a.val a.2 b.val b.2 h x hx x (hs ▸ hx) (Or.inl rfl)

/-- The left inclusion keeps the identity of each lower state. -/
theorem auxiliaryLiftFirstUnionLowerDefectLeft_injective :
    Function.Injective (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS) := by
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun d : CylHistoryOuterDefect H => d.val) (Sum.inl.inj he)))
  · cases he
  · cases he
  · apply congrArg Sum.inr
    exact cylAxisDefect_eq_of_separated_support_eq (Lₓ).innerSeparated a b
      ((Lₓ).innerSupportsNonempty _ a.2)
      (congrArg (fun d : CylHistoryInnerDefect H => d.val.support) (Sum.inr.inj he))

/-- The right inclusion keeps the identity of each lower state. -/
theorem auxiliaryLiftFirstUnionLowerDefectRight_injective :
    Function.Injective (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS) := by
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun d : CylHistoryOuterDefect H => d.val) (Sum.inl.inj he)))
  · cases he
  · cases he
  · apply congrArg Sum.inr
    exact cylAxisDefect_eq_of_separated_support_eq (Lᵧ).innerSeparated a b
      ((Lᵧ).innerSupportsNonempty _ a.2)
      (congrArg (fun d : CylHistoryInnerDefect H => d.val.support) (Sum.inr.inj he))

/-- The two inclusions have disjoint images. -/
theorem auxiliaryLiftFirstUnionLowerDefect_left_ne_right
    (a : CylHistoryDefect Lₓ) (b : CylHistoryDefect Lᵧ) :
    auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS a ≠ auxiliaryLiftFirstUnionLowerDefectRight X Y h hS b := by
  rcases a with a | a <;> rcases b with b | b <;> intro he
  · obtain ⟨x, hx⟩ := (Lₓ).outerSupportsNonempty a.val a.2
    have hs : a.val.support = b.val.support :=
      congrArg (fun d : CylHistoryOuterDefect H => d.val.support) (Sum.inl.inj he)
    exact auxiliaryLiftFirstOuterSupports_cross_separated X Y h a b x x hx (hs ▸ hx) (Or.inl rfl)
  · cases he
  · cases he
  · obtain ⟨x, hx⟩ := (Lₓ).innerSupportsNonempty a.val a.2
    have hs : a.val.support = b.val.support :=
      congrArg (fun d : CylHistoryInnerDefect H => d.val.support) (Sum.inr.inj he)
    exact auxiliaryLiftFirstInnerSupports_cross_separated X Y h a b x x hx (hs ▸ hx) (Or.inl rfl)

/-- The individual states of the merged history are exactly the two original families. -/
def auxiliaryLiftFirstUnionLowerDefectEquiv :
    (CylHistoryDefect Lₓ ⊕ CylHistoryDefect Lᵧ) ≃ CylHistoryDefect H :=
  Equiv.ofBijective (Sum.elim (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS)
    (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS)) (by
    constructor
    · rintro (a | a) (b | b) he
      · exact congrArg Sum.inl (auxiliaryLiftFirstUnionLowerDefectLeft_injective X Y h hS he)
      · exact (auxiliaryLiftFirstUnionLowerDefect_left_ne_right X Y h hS a b he).elim
      · exact (auxiliaryLiftFirstUnionLowerDefect_left_ne_right X Y h hS b a he.symm).elim
      · exact congrArg Sum.inr (auxiliaryLiftFirstUnionLowerDefectRight_injective X Y h hS he)
    · rintro (d | d)
      · rcases Finset.mem_union.mp d.2 with hD | hD
        · exact ⟨Sum.inl (Sum.inl ⟨d.val, hD⟩), rfl⟩
        · exact ⟨Sum.inr (Sum.inl ⟨d.val, hD⟩), rfl⟩
      · by_cases hN : N₁ ≠ 0
        · rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hN d.val).mp d.2 with ⟨a, ha⟩ | ⟨b, hb⟩
          · exact ⟨Sum.inl (Sum.inr a), congrArg Sum.inr (Subtype.ext ha)⟩
          · exact ⟨Sum.inr (Sum.inr b), congrArg Sum.inr (Subtype.ext hb)⟩
        · have hD : (H).innerDefects.Nonempty := ⟨d.val, d.2⟩
          have he : (H).innerDefects = ∅ := dite_eq_right hN
          rw [he] at hD
          exact (Finset.not_nonempty_empty hD).elim)

/-- Every included lower state of the first history retains its assigned footprint. -/
theorem auxiliaryLiftFirstUnionLowerDefectLeft_footprint (d : CylHistoryDefect Lₓ) :
    cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS d) =
      cylLiftFirstHistoryAssignedFootprint Lₓ d := by
  cases d with
  | inl d => rfl
  | inr d =>
      apply auxiliaryLiftFirstUnion_innerCarriedFootprint_eq_left X Y h hS (auxiliaryLiftFirstInner_active_of_mem X d)

/-- Every included lower state of the second history retains its assigned footprint. -/
theorem auxiliaryLiftFirstUnionLowerDefectRight_footprint (d : CylHistoryDefect Lᵧ) :
    cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS d) =
      cylLiftFirstHistoryAssignedFootprint Lᵧ d := by
  cases d with
  | inl d => rfl
  | inr d =>
      apply auxiliaryLiftFirstUnion_innerCarriedFootprint_eq_right X Y h hS (auxiliaryLiftFirstInner_active_of_mem Y d)

include h in
/-- Assigned footprints from separate input windows do not intersect. -/
theorem auxiliaryLiftFirstAssignedFootprints_cross_disjoint
    (d : CylHistoryDefect Lₓ) (e : CylHistoryDefect Lᵧ) :
    Disjoint (cylLiftFirstHistoryAssignedFootprint Lₓ d) (cylLiftFirstHistoryAssignedFootprint Lᵧ e) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  exact Finset.disjoint_left.mp h
    (auxiliaryLiftFirstBaseFace_mem_expandedFaces X (cylLiftFirstInterfaceLowerBaseObject Lₓ X.history.verticalDefects d)
      (Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩))
    (auxiliaryLiftFirstBaseFace_mem_expandedFaces Y (cylLiftFirstInterfaceLowerBaseObject Lᵧ Y.history.verticalDefects e)
      (Set.mem_iUnion₂.mpr ⟨e, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq'⟩))

/-- The lower overlap graph of the reassembled actual history is the disjoint
sum of the two original overlap graphs. -/
def auxiliaryLiftFirstUnionLowerGraphIso :
    (cylLiftFirstHistoryOverlapGraph Lₓ).sum (cylLiftFirstHistoryOverlapGraph Lᵧ) ≃g cylLiftFirstHistoryOverlapGraph H where
  toEquiv := auxiliaryLiftFirstUnionLowerDefectEquiv X Y h hS
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · change (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS a ≠ auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS b ∧
        (cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS a) ∩
          cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS b)).Nonempty) ↔ _
      rw [auxiliaryLiftFirstUnionLowerDefectLeft_footprint, auxiliaryLiftFirstUnionLowerDefectLeft_footprint]
      exact and_congr (not_congr (auxiliaryLiftFirstUnionLowerDefectLeft_injective X Y h hS).eq_iff) Iff.rfl
    · simp only [SimpleGraph.sum_adj]
      change (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS a ≠ auxiliaryLiftFirstUnionLowerDefectRight X Y h hS b ∧
        (cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS a) ∩
        cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS b)).Nonempty) ↔ False
      rw [auxiliaryLiftFirstUnionLowerDefectLeft_footprint, auxiliaryLiftFirstUnionLowerDefectRight_footprint,
        (Set.disjoint_iff_inter_eq_empty.mp (auxiliaryLiftFirstAssignedFootprints_cross_disjoint X Y h a b))]
      simp
    · simp only [SimpleGraph.sum_adj]
      change (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS a ≠ auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS b ∧
        (cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS a) ∩
        cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectLeft X Y h hS b)).Nonempty) ↔ False
      rw [auxiliaryLiftFirstUnionLowerDefectRight_footprint, auxiliaryLiftFirstUnionLowerDefectLeft_footprint,
        (Set.disjoint_iff_inter_eq_empty.mp (auxiliaryLiftFirstAssignedFootprints_cross_disjoint X Y h b a).symm)]
      simp
    · change (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS a ≠ auxiliaryLiftFirstUnionLowerDefectRight X Y h hS b ∧
        (cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS a) ∩
          cylLiftFirstHistoryAssignedFootprint H (auxiliaryLiftFirstUnionLowerDefectRight X Y h hS b)).Nonempty) ↔ _
      rw [auxiliaryLiftFirstUnionLowerDefectRight_footprint, auxiliaryLiftFirstUnionLowerDefectRight_footprint]
      exact and_congr (not_congr (auxiliaryLiftFirstUnionLowerDefectRight_injective X Y h hS).eq_iff) Iff.rfl

end Lower

section Graph

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}

private theorem sumGraph_reachable_inl_iff {a b : A} :
    (G.sum H).Reachable (Sum.inl a) (Sum.inl b) ↔ G.Reachable a b := by
  refine ⟨?_, fun h => h.map SimpleGraph.Embedding.sumInl.toHom⟩
  rw [(G.sum H).reachable_iff_reflTransGen]
  have path (v : A ⊕ B) (h : Relation.ReflTransGen (G.sum H).Adj (Sum.inl a) v) :
      ∃ b, v = Sum.inl b ∧ G.Reachable a b := by
    induction h with
    | refl => exact ⟨a, rfl, .refl _⟩
    | @tail v w hp hw ih =>
      obtain ⟨d, rfl, hAd⟩ := ih
      cases w with
      | inl e =>
        exact ⟨e, rfl, hAd.trans (SimpleGraph.sum_adj_inl.mp hw).reachable⟩
      | inr e =>
        exact (SimpleGraph.not_adj_sum_inl_inr d e hw).elim
  intro h
  obtain ⟨c, hc, hAc⟩ := path _ h
  exact Sum.inl.inj hc ▸ hAc

private theorem sumGraph_reachable_inr_iff {a b : B} :
    (G.sum H).Reachable (Sum.inr a) (Sum.inr b) ↔ H.Reachable a b := by
  exact (SimpleGraph.Iso.reachable_iff (φ := SimpleGraph.Iso.sumComm)).symm.trans
    sumGraph_reachable_inl_iff

end Graph

section LowerComponents

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "LX" => X.history.lower
local notation "LY" => Y.history.lower
local notation "LZ" => auxiliaryLiftFirstUnionTwoStepHistory X Y h hS

/-- The actual lower components of a merged auxiliary history, indexed by the two
original lower component families. -/
def auxiliaryLiftFirstUnionLowerComponentEquiv :
    ((cylLiftFirstHistoryOverlapGraph LX).ConnectedComponent ⊕
      (cylLiftFirstHistoryOverlapGraph LY).ConnectedComponent) ≃ (cylLiftFirstHistoryOverlapGraph LZ).ConnectedComponent :=
  (sumGraphComponentEquiv _ _).trans (auxiliaryLiftFirstUnionLowerGraphIso X Y h hS).connectedComponentEquiv

/-- Left inclusion of a lower component preserves its footprint under reassembly. -/
theorem auxiliaryLiftFirstUnionLowerComponent_footprint_left (C : (cylLiftFirstHistoryOverlapGraph LX).ConnectedComponent) :
    cylLiftFirstHistoryFootprint LZ (auxiliaryLiftFirstUnionLowerComponentEquiv X Y h hS (.inl C)) =
      cylLiftFirstHistoryFootprint LX C := by
  refine C.ind ?_
  intro a
  let e := auxiliaryLiftFirstUnionLowerGraphIso X Y h hS
  ext q
  simp only [cylLiftFirstHistoryFootprint, Set.mem_iUnion, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have he : auxiliaryLiftFirstUnionLowerComponentEquiv X Y h hS
      (.inl ((cylLiftFirstHistoryOverlapGraph LX).connectedComponentMk a)) =
      (cylLiftFirstHistoryOverlapGraph LZ).connectedComponentMk (e (.inl a)) := rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hq⟩
    let b := e.symm d
    have hdb : e b = d := e.apply_symm_apply d
    rw [← hdb, SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff] at hd
    cases hb : b with
    | inl w =>
      rw [hb] at hd hdb
      refine ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (sumGraph_reachable_inl_iff.mp hd), ?_⟩
      rw [← hdb] at hq
      exact (auxiliaryLiftFirstUnionLowerDefectLeft_footprint X Y h hS w) ▸ hq
    | inr w =>
      rw [hb] at hd
      exact (SimpleGraph.not_reachable_sum_inl_inr a w hd.symm).elim
  · rintro ⟨d, hd, hq⟩
    refine ⟨e (.inl d), ?_, ?_⟩
    · rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff]
      exact sumGraph_reachable_inl_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hd)
    · exact (auxiliaryLiftFirstUnionLowerDefectLeft_footprint X Y h hS d).symm ▸ hq

/-- Right inclusion of a lower component preserves its footprint under reassembly. -/
theorem auxiliaryLiftFirstUnionLowerComponent_footprint_right (C : (cylLiftFirstHistoryOverlapGraph LY).ConnectedComponent) :
    cylLiftFirstHistoryFootprint LZ (auxiliaryLiftFirstUnionLowerComponentEquiv X Y h hS (.inr C)) =
      cylLiftFirstHistoryFootprint LY C := by
  refine C.ind ?_
  intro a
  let e := auxiliaryLiftFirstUnionLowerGraphIso X Y h hS
  ext q
  simp only [cylLiftFirstHistoryFootprint, Set.mem_iUnion, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have he : auxiliaryLiftFirstUnionLowerComponentEquiv X Y h hS
      (.inr ((cylLiftFirstHistoryOverlapGraph LY).connectedComponentMk a)) =
      (cylLiftFirstHistoryOverlapGraph LZ).connectedComponentMk (e (.inr a)) := rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hq⟩
    let b := e.symm d
    have hdb : e b = d := e.apply_symm_apply d
    rw [← hdb, SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff] at hd
    cases hb : b with
    | inl w =>
      rw [hb] at hd
      exact (SimpleGraph.not_reachable_sum_inl_inr w a hd).elim
    | inr w =>
      rw [hb] at hd hdb
      refine ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (sumGraph_reachable_inr_iff.mp hd), ?_⟩
      rw [← hdb] at hq
      exact (auxiliaryLiftFirstUnionLowerDefectRight_footprint X Y h hS w) ▸ hq
  · rintro ⟨d, hd, hq⟩
    refine ⟨e (.inr d), ?_, ?_⟩
    · rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff]
      exact sumGraph_reachable_inr_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hd)
    · exact (auxiliaryLiftFirstUnionLowerDefectRight_footprint X Y h hS d).symm ▸ hq

end LowerComponents

section Base

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "LX" => X.history.lower
local notation "LY" => Y.history.lower
local notation "LZ" => auxiliaryLiftFirstUnionTwoStepHistory X Y h hS
local notation "FX" => X.history.verticalDefects
local notation "FY" => Y.history.verticalDefects
local notation "FZ" => auxiliaryLiftFirstUnionVerticalFamily X Y h hS

private theorem auxRebasedVertical_injective
    (Z : AuxiliaryInterfaceHistory S) {ρ : Cube → Bool}
    (f : ↥Z.history.verticalDefects → CylAxisDefect (auxiliaryPeriodMap S) 2 ρ)
    (hf : ∀ a, (f a).support = a.val.support) :
    Function.Injective f := by
  intro a b hab
  apply Subtype.ext
  by_contra hn
  obtain ⟨x, hx⟩ := Z.history.verticalNonempty a.val a.2
  have he : a.val.support = b.val.support := (hf a).symm.trans
    ((congrArg CylAxisDefect.support hab).trans (hf b))
  exact Z.history.verticalSeparated a.val a.2 b.val b.2 hn x hx x (he ▸ hx) (Or.inl rfl)

/-- Both input vertical families are represented faithfully in the merged family. -/
theorem auxiliaryLiftFirstUnionVerticalDefect_bijective :
    Function.Bijective (fun a : ↥FX ⊕ ↥FY =>
      show ↥FZ from match a with
      | .inl d => ⟨auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS d, Finset.mem_union_left _
          ((cylRebasedFamily_mem_iff _ _).mpr ⟨d, rfl⟩)⟩
      | .inr d => ⟨auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS d, Finset.mem_union_right _
          ((cylRebasedFamily_mem_iff _ _).mpr ⟨d, rfl⟩)⟩) := by
  let f := auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS
  let g := auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS
  have hne (a : ↥FX) (b : ↥FY) : f a ≠ g b := by
    intro he
    obtain ⟨x, hx⟩ := X.history.verticalNonempty a.val a.2
    have hs : a.val.support = b.val.support := congrArg CylAxisDefect.support he
    exact auxiliaryLiftFirstVerticalSupports_cross_separated X Y h hS a b x x hx (hs ▸ hx) (Or.inl rfl)
  constructor
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (auxRebasedVertical_injective X f (fun _ => rfl)
        (congrArg Subtype.val hab))
    · exact (hne a b (congrArg Subtype.val hab)).elim
    · exact (hne b a (congrArg Subtype.val hab).symm).elim
    · exact congrArg Sum.inr (auxRebasedVertical_injective Y g (fun _ => rfl)
        (congrArg Subtype.val hab))
  · intro c
    rcases Finset.mem_union.mp c.2 with hc | hc
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff f _).mp hc
      exact ⟨Sum.inl a, Subtype.ext ha⟩
    · obtain ⟨a, ha⟩ := (cylRebasedFamily_mem_iff g _).mp hc
      exact ⟨Sum.inr a, Subtype.ext ha⟩

/-- Canonical bijection of the actual vertical states. -/
def auxiliaryLiftFirstUnionVerticalDefectEquiv : (↥FX ⊕ ↥FY) ≃ ↥FZ :=
  Equiv.ofBijective _ (auxiliaryLiftFirstUnionVerticalDefect_bijective X Y h hS)

/-- All base objects come from the two original families of base objects. -/
def auxiliaryLiftFirstUnionBaseObjectEquiv :
    CylLiftFirstInterfaceBaseObject LX FX ⊕ CylLiftFirstInterfaceBaseObject LY FY ≃ CylLiftFirstInterfaceBaseObject LZ FZ :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (auxiliaryLiftFirstUnionLowerComponentEquiv X Y h hS)
      (auxiliaryLiftFirstUnionVerticalDefectEquiv X Y h hS))

/-- An included base object of the first history retains its assigned footprint. -/
theorem auxiliaryLiftFirstUnionBaseObjectLeft_footprint (d : CylLiftFirstInterfaceBaseObject LX FX) :
    cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (auxiliaryLiftFirstUnionBaseObjectEquiv X Y h hS (.inl d)) =
      cylLiftFirstInterfaceBaseAssignedFootprint LX FX d := by
  cases d with
  | inl C => exact auxiliaryLiftFirstUnionLowerComponent_footprint_left X Y h hS C
  | inr d => rfl

/-- An included base object of the second history retains its assigned footprint. -/
theorem auxiliaryLiftFirstUnionBaseObjectRight_footprint (d : CylLiftFirstInterfaceBaseObject LY FY) :
    cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (auxiliaryLiftFirstUnionBaseObjectEquiv X Y h hS (.inr d)) =
      cylLiftFirstInterfaceBaseAssignedFootprint LY FY d := by
  cases d with
  | inl C => exact auxiliaryLiftFirstUnionLowerComponent_footprint_right X Y h hS C
  | inr d => rfl

include h in
/-- Separate histories have no base overlap edges across their expanded windows. -/
theorem auxiliaryLiftFirstBaseFootprints_cross_disjoint
    (d : CylLiftFirstInterfaceBaseObject LX FX) (e : CylLiftFirstInterfaceBaseObject LY FY) :
    Disjoint (cylLiftFirstInterfaceBaseAssignedFootprint LX FX d) (cylLiftFirstInterfaceBaseAssignedFootprint LY FY e) := by
  apply Set.disjoint_left.mpr
  intro q hq he
  exact Finset.disjoint_left.mp h (auxiliaryLiftFirstBaseFace_mem_expandedFaces X d hq)
    (auxiliaryLiftFirstBaseFace_mem_expandedFaces Y e he)

/-- The base overlap graph of the merged history is the disjoint sum of the
two original base overlap graphs. -/
def auxiliaryLiftFirstUnionBaseGraphIso :
    (cylLiftFirstInterfaceBaseOverlapGraph LX FX).sum (cylLiftFirstInterfaceBaseOverlapGraph LY FY) ≃g
      cylLiftFirstInterfaceBaseOverlapGraph LZ FZ where
  toEquiv := auxiliaryLiftFirstUnionBaseObjectEquiv X Y h hS
  map_rel_iff' := by
    let e := auxiliaryLiftFirstUnionBaseObjectEquiv X Y h hS
    rintro (a | a) (b | b)
    · simp only [SimpleGraph.sum_adj]
      change (e (.inl a) ≠ e (.inl b) ∧
        (cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inl a)) ∩
          cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inl b))).Nonempty) ↔ _
      rw [auxiliaryLiftFirstUnionBaseObjectLeft_footprint, auxiliaryLiftFirstUnionBaseObjectLeft_footprint]
      exact and_congr (not_congr (e.injective.comp Sum.inl_injective).eq_iff) Iff.rfl
    · simp only [SimpleGraph.sum_adj]
      change (e (.inl a) ≠ e (.inr b) ∧
        (cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inl a)) ∩
          cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inr b))).Nonempty) ↔ False
      rw [auxiliaryLiftFirstUnionBaseObjectLeft_footprint, auxiliaryLiftFirstUnionBaseObjectRight_footprint,
        Set.disjoint_iff_inter_eq_empty.mp (auxiliaryLiftFirstBaseFootprints_cross_disjoint X Y h a b)]
      simp
    · simp only [SimpleGraph.sum_adj]
      change (e (.inr a) ≠ e (.inl b) ∧
        (cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inr a)) ∩
          cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inl b))).Nonempty) ↔ False
      rw [auxiliaryLiftFirstUnionBaseObjectRight_footprint, auxiliaryLiftFirstUnionBaseObjectLeft_footprint,
        Set.disjoint_iff_inter_eq_empty.mp (auxiliaryLiftFirstBaseFootprints_cross_disjoint X Y h b a).symm]
      simp
    · simp only [SimpleGraph.sum_adj]
      change (e (.inr a) ≠ e (.inr b) ∧
        (cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inr a)) ∩
          cylLiftFirstInterfaceBaseAssignedFootprint LZ FZ (e (.inr b))).Nonempty) ↔ _
      rw [auxiliaryLiftFirstUnionBaseObjectRight_footprint, auxiliaryLiftFirstUnionBaseObjectRight_footprint]
      exact and_congr (not_congr (e.injective.comp Sum.inr_injective).eq_iff) Iff.rfl

/-- Every actual base component of the reassembled history has an original. -/
def auxiliaryLiftFirstUnionBaseComponentEquiv :
    (AuxiliaryLiftFirstBaseComponent X ⊕ AuxiliaryLiftFirstBaseComponent Y) ≃
      AuxiliaryLiftFirstBaseComponent (auxiliaryLiftFirstUnionHistory X Y h hS) :=
  (sumGraphComponentEquiv _ _).trans (auxiliaryLiftFirstUnionBaseGraphIso X Y h hS).connectedComponentEquiv

/-- The base component inserted from the first history retains its old footprint. -/
theorem auxiliaryLiftFirstUnionBaseComponent_oldFootprint_left (C : AuxiliaryLiftFirstBaseComponent X) :
    (cylLiftFirstInterfaceBaseFootprintComponents LZ FZ
      (auxiliaryLiftFirstUnionBaseComponentEquiv X Y h hS (.inl C))).1 =
      (cylLiftFirstInterfaceBaseFootprintComponents LX FX C).1 := by
  ext q
  simp only [cylLiftFirstInterfaceBaseFootprintComponents, Set.mem_iUnion]
  have he := sumGraphComponent_support_left (auxiliaryLiftFirstUnionBaseGraphIso X Y h hS) C
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨a, ha, rfl⟩ := he ▸ hd
    exact ⟨a, ha, (auxiliaryLiftFirstUnionBaseObjectLeft_footprint X Y h hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨_, he.symm ▸ (Set.mem_image_of_mem _ ha),
      (auxiliaryLiftFirstUnionBaseObjectLeft_footprint X Y h hS a).symm ▸ hq⟩

/-- The base component inserted from the second history retains its old footprint. -/
theorem auxiliaryLiftFirstUnionBaseComponent_oldFootprint_right (C : AuxiliaryLiftFirstBaseComponent Y) :
    (cylLiftFirstInterfaceBaseFootprintComponents LZ FZ
      (auxiliaryLiftFirstUnionBaseComponentEquiv X Y h hS (.inr C))).1 =
      (cylLiftFirstInterfaceBaseFootprintComponents LY FY C).1 := by
  ext q
  simp only [cylLiftFirstInterfaceBaseFootprintComponents, Set.mem_iUnion]
  have he := sumGraphComponent_support_right (auxiliaryLiftFirstUnionBaseGraphIso X Y h hS) C
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨a, ha, rfl⟩ := he ▸ hd
    exact ⟨a, ha, (auxiliaryLiftFirstUnionBaseObjectRight_footprint X Y h hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨_, he.symm ▸ (Set.mem_image_of_mem _ ha),
      (auxiliaryLiftFirstUnionBaseObjectRight_footprint X Y h hS a).symm ▸ hq⟩

end Base

end
end TiltedIsing.Impl.Interface
