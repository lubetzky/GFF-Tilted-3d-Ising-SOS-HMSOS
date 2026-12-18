-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryLowerComponents

/-! # Base overlap graph of independently inserted histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "LX" => X.history.lower
local notation "LY" => Y.history.lower
local notation "LZ" => auxiliaryUnionTwoStepHistory X Y h hS
local notation "FX" => X.history.verticalDefects
local notation "FY" => Y.history.verticalDefects
local notation "FZ" => auxiliaryUnionVerticalFamily X Y h hS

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
theorem auxiliaryUnionVerticalDefect_bijective :
    Function.Bijective (fun a : ↥FX ⊕ ↥FY =>
      show ↥FZ from match a with
      | .inl d => ⟨auxiliaryUnionVerticalDefectLeft X Y h hS d, Finset.mem_union_left _
          ((cylRebasedFamily_mem_iff _ _).mpr ⟨d, rfl⟩)⟩
      | .inr d => ⟨auxiliaryUnionVerticalDefectRight X Y h hS d, Finset.mem_union_right _
          ((cylRebasedFamily_mem_iff _ _).mpr ⟨d, rfl⟩)⟩) := by
  let f := auxiliaryUnionVerticalDefectLeft X Y h hS
  let g := auxiliaryUnionVerticalDefectRight X Y h hS
  have hne (a : ↥FX) (b : ↥FY) : f a ≠ g b := by
    intro he
    obtain ⟨x, hx⟩ := X.history.verticalNonempty a.val a.2
    have hs : a.val.support = b.val.support := congrArg CylAxisDefect.support he
    exact auxiliaryVerticalSupports_cross_separated X Y h hS a b x x hx (hs ▸ hx) (Or.inl rfl)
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
def auxiliaryUnionVerticalDefectEquiv : (↥FX ⊕ ↥FY) ≃ ↥FZ :=
  Equiv.ofBijective _ (auxiliaryUnionVerticalDefect_bijective X Y h hS)

/-- All base objects come from the two original families of base objects. -/
def auxiliaryUnionBaseObjectEquiv :
    CylInterfaceBaseObject LX FX ⊕ CylInterfaceBaseObject LY FY ≃ CylInterfaceBaseObject LZ FZ :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (auxiliaryUnionLowerComponentEquiv X Y h hS)
      (auxiliaryUnionVerticalDefectEquiv X Y h hS))

/-- An included base object of the first history retains its assigned footprint. -/
theorem auxiliaryUnionBaseObjectLeft_footprint (d : CylInterfaceBaseObject LX FX) :
    cylInterfaceBaseAssignedFootprint LZ FZ (auxiliaryUnionBaseObjectEquiv X Y h hS (.inl d)) =
      cylInterfaceBaseAssignedFootprint LX FX d := by
  cases d with
  | inl C => exact auxiliaryUnionLowerComponent_footprint_left X Y h hS C
  | inr d => rfl

/-- An included base object of the second history retains its assigned footprint. -/
theorem auxiliaryUnionBaseObjectRight_footprint (d : CylInterfaceBaseObject LY FY) :
    cylInterfaceBaseAssignedFootprint LZ FZ (auxiliaryUnionBaseObjectEquiv X Y h hS (.inr d)) =
      cylInterfaceBaseAssignedFootprint LY FY d := by
  cases d with
  | inl C => exact auxiliaryUnionLowerComponent_footprint_right X Y h hS C
  | inr d => rfl

include h in
/-- Separate histories have no base overlap edges across their expanded windows. -/
theorem auxiliaryBaseFootprints_cross_disjoint
    (d : CylInterfaceBaseObject LX FX) (e : CylInterfaceBaseObject LY FY) :
    Disjoint (cylInterfaceBaseAssignedFootprint LX FX d) (cylInterfaceBaseAssignedFootprint LY FY e) := by
  apply Set.disjoint_left.mpr
  intro q hq he
  exact Finset.disjoint_left.mp h (auxiliaryBaseFace_mem_expandedFaces X d hq)
    (auxiliaryBaseFace_mem_expandedFaces Y e he)

/-- The base overlap graph of the merged history is the disjoint sum of the
two original base overlap graphs. -/
def auxiliaryUnionBaseGraphIso :
    (cylInterfaceBaseOverlapGraph LX FX).sum (cylInterfaceBaseOverlapGraph LY FY) ≃g
      cylInterfaceBaseOverlapGraph LZ FZ where
  toEquiv := auxiliaryUnionBaseObjectEquiv X Y h hS
  map_rel_iff' := by
    let e := auxiliaryUnionBaseObjectEquiv X Y h hS
    rintro (a | a) (b | b)
    · simp only [SimpleGraph.sum_adj]
      change (e (.inl a) ≠ e (.inl b) ∧
        (cylInterfaceBaseAssignedFootprint LZ FZ (e (.inl a)) ∩
          cylInterfaceBaseAssignedFootprint LZ FZ (e (.inl b))).Nonempty) ↔ _
      rw [auxiliaryUnionBaseObjectLeft_footprint, auxiliaryUnionBaseObjectLeft_footprint]
      exact and_congr (not_congr (e.injective.comp Sum.inl_injective).eq_iff) Iff.rfl
    · simp only [SimpleGraph.sum_adj]
      change (e (.inl a) ≠ e (.inr b) ∧
        (cylInterfaceBaseAssignedFootprint LZ FZ (e (.inl a)) ∩
          cylInterfaceBaseAssignedFootprint LZ FZ (e (.inr b))).Nonempty) ↔ False
      rw [auxiliaryUnionBaseObjectLeft_footprint, auxiliaryUnionBaseObjectRight_footprint,
        Set.disjoint_iff_inter_eq_empty.mp (auxiliaryBaseFootprints_cross_disjoint X Y h a b)]
      simp
    · simp only [SimpleGraph.sum_adj]
      change (e (.inr a) ≠ e (.inl b) ∧
        (cylInterfaceBaseAssignedFootprint LZ FZ (e (.inr a)) ∩
          cylInterfaceBaseAssignedFootprint LZ FZ (e (.inl b))).Nonempty) ↔ False
      rw [auxiliaryUnionBaseObjectRight_footprint, auxiliaryUnionBaseObjectLeft_footprint,
        Set.disjoint_iff_inter_eq_empty.mp (auxiliaryBaseFootprints_cross_disjoint X Y h b a).symm]
      simp
    · simp only [SimpleGraph.sum_adj]
      change (e (.inr a) ≠ e (.inr b) ∧
        (cylInterfaceBaseAssignedFootprint LZ FZ (e (.inr a)) ∩
          cylInterfaceBaseAssignedFootprint LZ FZ (e (.inr b))).Nonempty) ↔ _
      rw [auxiliaryUnionBaseObjectRight_footprint, auxiliaryUnionBaseObjectRight_footprint]
      exact and_congr (not_congr (e.injective.comp Sum.inr_injective).eq_iff) Iff.rfl

/-- Every actual base component of the reassembled history has an original. -/
def auxiliaryUnionBaseComponentEquiv :
    (AuxiliaryHistoryBaseComponent X ⊕ AuxiliaryHistoryBaseComponent Y) ≃
      AuxiliaryHistoryBaseComponent (auxiliaryUnionHistory X Y h hS) :=
  (sumGraphComponentEquiv _ _).trans (auxiliaryUnionBaseGraphIso X Y h hS).connectedComponentEquiv

/-- The base component inserted from the first history retains its old footprint. -/
theorem auxiliaryUnionBaseComponent_oldFootprint_left (C : AuxiliaryHistoryBaseComponent X) :
    (cylInterfaceBaseFootprintComponents LZ FZ
      (auxiliaryUnionBaseComponentEquiv X Y h hS (.inl C))).1 =
      (cylInterfaceBaseFootprintComponents LX FX C).1 := by
  ext q
  simp only [cylInterfaceBaseFootprintComponents, Set.mem_iUnion]
  have he := sumGraphComponent_support_left (auxiliaryUnionBaseGraphIso X Y h hS) C
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨a, ha, rfl⟩ := he ▸ hd
    exact ⟨a, ha, (auxiliaryUnionBaseObjectLeft_footprint X Y h hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨_, he.symm ▸ (Set.mem_image_of_mem _ ha),
      (auxiliaryUnionBaseObjectLeft_footprint X Y h hS a).symm ▸ hq⟩

/-- The base component inserted from the second history retains its old footprint. -/
theorem auxiliaryUnionBaseComponent_oldFootprint_right (C : AuxiliaryHistoryBaseComponent Y) :
    (cylInterfaceBaseFootprintComponents LZ FZ
      (auxiliaryUnionBaseComponentEquiv X Y h hS (.inr C))).1 =
      (cylInterfaceBaseFootprintComponents LY FY C).1 := by
  ext q
  simp only [cylInterfaceBaseFootprintComponents, Set.mem_iUnion]
  have he := sumGraphComponent_support_right (auxiliaryUnionBaseGraphIso X Y h hS) C
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨a, ha, rfl⟩ := he ▸ hd
    exact ⟨a, ha, (auxiliaryUnionBaseObjectRight_footprint X Y h hS a) ▸ hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨_, he.symm ▸ (Set.mem_image_of_mem _ ha),
      (auxiliaryUnionBaseObjectRight_footprint X Y h hS a).symm ▸ hq⟩

end
end TiltedIsing.Impl.Interface
