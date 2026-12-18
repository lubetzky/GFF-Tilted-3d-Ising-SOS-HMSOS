-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryCarriers
public import Mathlib.Combinatorics.SimpleGraph.Sum
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent

/-! # Lower overlap graph under independent auxiliary insertion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => auxiliaryUnionTwoStepHistory X Y h hS
local notation "Lₓ" => X.history.lower
local notation "Lᵧ" => Y.history.lower
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- A genuine inner defect can occur only when the inner sorting direction is active. -/
theorem auxiliaryInner_active_of_mem
    (a : CylHistoryInnerDefect Lₓ) : N₁ ≠ 0 := by
  intro hz
  have hm : (Lₓ).innerDefects.Nonempty := ⟨a.val, a.2⟩
  rw [(auxiliaryHistory_inactiveDefects X).2 hz] at hm
  exact Finset.not_nonempty_empty hm

/-- Inclusion of lower states of the first history in the merged history. -/
def auxiliaryUnionLowerDefectLeft : CylHistoryDefect Lₓ → CylHistoryDefect H
  | .inl a => .inl ⟨a.val, Finset.mem_union_left _ a.2⟩
  | .inr a => .inr ⟨auxiliaryUnionInnerDefectLeft X Y h hS (auxiliaryInner_active_of_mem X a) a,
    (auxiliaryUnionInnerFamily_mem_iff X Y h hS (auxiliaryInner_active_of_mem X a) _).mpr
      (Or.inl ⟨a, rfl⟩)⟩

/-- Inclusion of lower states of the second history in the merged history. -/
def auxiliaryUnionLowerDefectRight : CylHistoryDefect Lᵧ → CylHistoryDefect H
  | .inl a => .inl ⟨a.val, Finset.mem_union_right _ a.2⟩
  | .inr a => .inr ⟨auxiliaryUnionInnerDefectRight X Y h hS (auxiliaryInner_active_of_mem Y a) a,
    (auxiliaryUnionInnerFamily_mem_iff X Y h hS (auxiliaryInner_active_of_mem Y a) _).mpr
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
theorem auxiliaryUnionLowerDefectLeft_injective :
    Function.Injective (auxiliaryUnionLowerDefectLeft X Y h hS) := by
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun d : CylHistoryOuterDefect H => d.val) (Sum.inl.inj he)))
  · cases he
  · cases he
  · apply congrArg Sum.inr
    exact cylAxisDefect_eq_of_separated_support_eq (Lₓ).innerSeparated a b
      ((Lₓ).innerSupportsNonempty _ a.2)
      (congrArg (fun d : CylHistoryInnerDefect H => d.val.support) (Sum.inr.inj he))

/-- The right inclusion keeps the identity of each lower state. -/
theorem auxiliaryUnionLowerDefectRight_injective :
    Function.Injective (auxiliaryUnionLowerDefectRight X Y h hS) := by
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun d : CylHistoryOuterDefect H => d.val) (Sum.inl.inj he)))
  · cases he
  · cases he
  · apply congrArg Sum.inr
    exact cylAxisDefect_eq_of_separated_support_eq (Lᵧ).innerSeparated a b
      ((Lᵧ).innerSupportsNonempty _ a.2)
      (congrArg (fun d : CylHistoryInnerDefect H => d.val.support) (Sum.inr.inj he))

/-- The two inclusions have disjoint images. -/
theorem auxiliaryUnionLowerDefect_left_ne_right
    (a : CylHistoryDefect Lₓ) (b : CylHistoryDefect Lᵧ) :
    auxiliaryUnionLowerDefectLeft X Y h hS a ≠ auxiliaryUnionLowerDefectRight X Y h hS b := by
  rcases a with a | a <;> rcases b with b | b <;> intro he
  · obtain ⟨x, hx⟩ := (Lₓ).outerSupportsNonempty a.val a.2
    have hs : a.val.support = b.val.support :=
      congrArg (fun d : CylHistoryOuterDefect H => d.val.support) (Sum.inl.inj he)
    exact auxiliaryOuterSupports_cross_separated X Y h a b x x hx (hs ▸ hx) (Or.inl rfl)
  · cases he
  · cases he
  · obtain ⟨x, hx⟩ := (Lₓ).innerSupportsNonempty a.val a.2
    have hs : a.val.support = b.val.support :=
      congrArg (fun d : CylHistoryInnerDefect H => d.val.support) (Sum.inr.inj he)
    exact auxiliaryInnerSupports_cross_separated X Y h a b x x hx (hs ▸ hx) (Or.inl rfl)

/-- The individual states of the merged history are exactly the two original families. -/
def auxiliaryUnionLowerDefectEquiv :
    (CylHistoryDefect Lₓ ⊕ CylHistoryDefect Lᵧ) ≃ CylHistoryDefect H :=
  Equiv.ofBijective (Sum.elim (auxiliaryUnionLowerDefectLeft X Y h hS)
    (auxiliaryUnionLowerDefectRight X Y h hS)) (by
    constructor
    · rintro (a | a) (b | b) he
      · exact congrArg Sum.inl (auxiliaryUnionLowerDefectLeft_injective X Y h hS he)
      · exact (auxiliaryUnionLowerDefect_left_ne_right X Y h hS a b he).elim
      · exact (auxiliaryUnionLowerDefect_left_ne_right X Y h hS b a he.symm).elim
      · exact congrArg Sum.inr (auxiliaryUnionLowerDefectRight_injective X Y h hS he)
    · rintro (d | d)
      · rcases Finset.mem_union.mp d.2 with hD | hD
        · exact ⟨Sum.inl (Sum.inl ⟨d.val, hD⟩), rfl⟩
        · exact ⟨Sum.inr (Sum.inl ⟨d.val, hD⟩), rfl⟩
      · by_cases hN : N₁ ≠ 0
        · rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hN d.val).mp d.2 with ⟨a, ha⟩ | ⟨b, hb⟩
          · exact ⟨Sum.inl (Sum.inr a), congrArg Sum.inr (Subtype.ext ha)⟩
          · exact ⟨Sum.inr (Sum.inr b), congrArg Sum.inr (Subtype.ext hb)⟩
        · have hD : (H).innerDefects.Nonempty := ⟨d.val, d.2⟩
          have he : (H).innerDefects = ∅ := dite_eq_right hN
          rw [he] at hD
          exact (Finset.not_nonempty_empty hD).elim)

/-- Every included lower state of the first history retains its assigned footprint. -/
theorem auxiliaryUnionLowerDefectLeft_footprint (d : CylHistoryDefect Lₓ) :
    cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectLeft X Y h hS d) =
      cylHistoryAssignedFootprint Lₓ d := by
  cases d with
  | inl d => rfl
  | inr d =>
      apply auxiliaryUnion_innerCarriedFootprint_eq_left X Y h hS (auxiliaryInner_active_of_mem X d)

/-- Every included lower state of the second history retains its assigned footprint. -/
theorem auxiliaryUnionLowerDefectRight_footprint (d : CylHistoryDefect Lᵧ) :
    cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectRight X Y h hS d) =
      cylHistoryAssignedFootprint Lᵧ d := by
  cases d with
  | inl d => rfl
  | inr d =>
      apply auxiliaryUnion_innerCarriedFootprint_eq_right X Y h hS (auxiliaryInner_active_of_mem Y d)

include h in
/-- Assigned footprints from separate input windows do not intersect. -/
theorem auxiliaryAssignedFootprints_cross_disjoint
    (d : CylHistoryDefect Lₓ) (e : CylHistoryDefect Lᵧ) :
    Disjoint (cylHistoryAssignedFootprint Lₓ d) (cylHistoryAssignedFootprint Lᵧ e) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  exact Finset.disjoint_left.mp h
    (auxiliaryBaseFace_mem_expandedFaces X (cylInterfaceLowerBaseObject Lₓ X.history.verticalDefects d)
      (cylHistoryAssignedFootprint_subset_component Lₓ d hq))
    (auxiliaryBaseFace_mem_expandedFaces Y (cylInterfaceLowerBaseObject Lᵧ Y.history.verticalDefects e)
      (cylHistoryAssignedFootprint_subset_component Lᵧ e hq'))

/-- The lower overlap graph of the reassembled actual history is the disjoint
sum of the two original overlap graphs. -/
def auxiliaryUnionLowerGraphIso :
    (cylHistoryOverlapGraph Lₓ).sum (cylHistoryOverlapGraph Lᵧ) ≃g cylHistoryOverlapGraph H where
  toEquiv := auxiliaryUnionLowerDefectEquiv X Y h hS
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · change (auxiliaryUnionLowerDefectLeft X Y h hS a ≠ auxiliaryUnionLowerDefectLeft X Y h hS b ∧
        (cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectLeft X Y h hS a) ∩
          cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectLeft X Y h hS b)).Nonempty) ↔ _
      rw [auxiliaryUnionLowerDefectLeft_footprint, auxiliaryUnionLowerDefectLeft_footprint]
      exact and_congr (not_congr (auxiliaryUnionLowerDefectLeft_injective X Y h hS).eq_iff) Iff.rfl
    · simp only [SimpleGraph.sum_adj]
      change (auxiliaryUnionLowerDefectLeft X Y h hS a ≠ auxiliaryUnionLowerDefectRight X Y h hS b ∧
        (cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectLeft X Y h hS a) ∩
        cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectRight X Y h hS b)).Nonempty) ↔ False
      rw [auxiliaryUnionLowerDefectLeft_footprint, auxiliaryUnionLowerDefectRight_footprint,
        (Set.disjoint_iff_inter_eq_empty.mp (auxiliaryAssignedFootprints_cross_disjoint X Y h a b))]
      simp
    · simp only [SimpleGraph.sum_adj]
      change (auxiliaryUnionLowerDefectRight X Y h hS a ≠ auxiliaryUnionLowerDefectLeft X Y h hS b ∧
        (cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectRight X Y h hS a) ∩
        cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectLeft X Y h hS b)).Nonempty) ↔ False
      rw [auxiliaryUnionLowerDefectRight_footprint, auxiliaryUnionLowerDefectLeft_footprint,
        (Set.disjoint_iff_inter_eq_empty.mp (auxiliaryAssignedFootprints_cross_disjoint X Y h b a).symm)]
      simp
    · change (auxiliaryUnionLowerDefectRight X Y h hS a ≠ auxiliaryUnionLowerDefectRight X Y h hS b ∧
        (cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectRight X Y h hS a) ∩
          cylHistoryAssignedFootprint H (auxiliaryUnionLowerDefectRight X Y h hS b)).Nonempty) ↔ _
      rw [auxiliaryUnionLowerDefectRight_footprint, auxiliaryUnionLowerDefectRight_footprint]
      exact and_congr (not_congr (auxiliaryUnionLowerDefectRight_injective X Y h hS).eq_iff) Iff.rfl

end
end TiltedIsing.Impl.Interface
