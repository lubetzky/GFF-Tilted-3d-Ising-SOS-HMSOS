-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLowerCover
public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding

/-! # The row and dot cover of a base interface component

§3.3.4 [`sec:interface-coefficients`] (`prop:interface-mixed-envelopes`): "a base interface
component of footprint `P` and excess `E` has a cover by at most `CE` singleton tiles and straight
rows of identical lozenges, with multiplicity at most seventy-five."  The footprint of the base
component `a` is the union of the lower footprints `P_C` of its SOS components and the third-stage
footprints `F_δ` of its vertical defects; `atomPieces a` is the union of `lowerPieces`
(`InterfaceLowerCover`, multiplicity fifty) and the third-stage covers `thirdStagePieces`
(`InterfaceThirdStageCover`, multiplicity twenty-five).

* `atomPieces_tiles`: exact cover of the tile codes of the footprint;
* `atomPieces_card_le`: at most `75 E_{1,2} + 38 E_3 ≤ 75 E` pieces, `E = interfaceProposedGroupEnergy`;
* `atomPieces_mult_le`: every tile lies in at most `75 = 50 + 25` pieces;
* `atomPieces_rows`: rows lie in the reference and project injectively.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance atomCoverTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ

/-- A monotone periodic reference is a graph over its vertical columns. -/
theorem referenceGraph (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    IsGraphConfiguration φ.1 :=
  graphConfiguration_of_verticalAntitone φ.1 ((physicalFootprintReference φ hφ).ends 2) hφ.2.2

/-- The pieces of the lower cover of all lower components of the base component. -/
def atomLowerPieces (a : Atom) : Finset StackCoverPiece :=
  Finset.univ.biUnion fun C => lowerPieces a.history.lower C

/-- The pieces of the third-stage covers of all vertical defects of the base component. -/
def atomVerticalPieces (a : Atom) : Finset StackCoverPiece :=
  a.history.verticalDefects.attach.biUnion fun d =>
    thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)

/-- The row and dot cover of a base interface component. -/
def atomPieces (a : Atom) : Finset StackCoverPiece := atomLowerPieces a ∪ atomVerticalPieces a

theorem mem_atomPieces_iff (a : Atom) (p : StackCoverPiece) :
    p ∈ atomPieces a ↔
      (∃ C, p ∈ lowerPieces a.history.lower C) ∨
        ∃ d ∈ a.history.verticalDefects, p ∈ thirdStagePieces φ.1 (axisDefectStackCoverSlots d) := by
  simp only [atomPieces, atomLowerPieces, atomVerticalPieces, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_attach]
  constructor
  · rintro (h | ⟨d, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d.1, d.2, h⟩
  · rintro (h | ⟨d, hd, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨d, hd⟩, h⟩

/-- The planar footprint of a base component: lower footprints and third-stage footprints. -/
theorem mem_interfaceProposedGroupFootprint_iff (a : Atom) (q : OrientedReferenceFace) :
    q ∈ interfaceProposedGroupFootprint a ↔
      (∃ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        q ∈ historyFootprint a.history.lower C) ∨
      ∃ d ∈ a.history.verticalDefects,
        q ∈ axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) := by
  unfold interfaceProposedGroupFootprint interfaceBaseFootprintComponents
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, -, hq⟩
    cases x with
    | inl C => exact Or.inl ⟨C, hq⟩
    | inr d => exact Or.inr ⟨d.1, d.2, hq⟩
  · rintro (⟨C, hq⟩ | ⟨d, hd, hq⟩)
    · exact ⟨Sum.inl C, a.everyMemberBelongs _, hq⟩
    · exact ⟨Sum.inr ⟨d, hd⟩, a.everyMemberBelongs _, hq⟩

/-- The cover is exact: the projected tiles of the pieces are the tile codes of the footprint. -/
theorem atomPieces_tiles (a : Atom) :
    (⋃ p ∈ atomPieces a, (projectedPieceTiles n Θ₁ Θ₂ p : Set _)) =
      faceTile n Θ₁ Θ₂ '' interfaceProposedGroupFootprint a := by
  have hG := referenceGraph φ hφ
  ext t
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨p, hp, ht⟩
    rcases (mem_atomPieces_iff a p).mp hp with ⟨C, hpC⟩ | ⟨d, hd, hpd⟩
    · have : t ∈ faceTile n Θ₁ Θ₂ '' historyFootprint a.history.lower C := by
        rw [← lowerPieces_tiles]; exact Set.mem_iUnion₂.mpr ⟨p, hpC, ht⟩
      obtain ⟨q, hq, rfl⟩ := this
      exact ⟨q, (mem_interfaceProposedGroupFootprint_iff a q).mpr (Or.inl ⟨C, hq⟩), rfl⟩
    · have : t ∈ faceTile n Θ₁ Θ₂ ''
          axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) := by
        rw [vertical_footprint_tiles hφ hG d (a.history.verticalNonempty d hd)]
        exact Set.mem_iUnion₂.mpr ⟨p, hpd, ht⟩
      obtain ⟨q, hq, rfl⟩ := this
      exact ⟨q, (mem_interfaceProposedGroupFootprint_iff a q).mpr (Or.inr ⟨d, hd, hq⟩), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases (mem_interfaceProposedGroupFootprint_iff a q).mp hq with ⟨C, hqC⟩ | ⟨d, hd, hqd⟩
    · have : faceTile n Θ₁ Θ₂ q ∈ faceTile n Θ₁ Θ₂ '' historyFootprint a.history.lower C :=
        ⟨q, hqC, rfl⟩
      rw [← lowerPieces_tiles] at this
      obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp this
      exact ⟨p, (mem_atomPieces_iff a p).mpr (Or.inl ⟨C, hp⟩), ht⟩
    · have : faceTile n Θ₁ Θ₂ q ∈ faceTile n Θ₁ Θ₂ ''
          axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) := ⟨q, hqd, rfl⟩
      rw [vertical_footprint_tiles hφ hG d (a.history.verticalNonempty d hd)] at this
      obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp this
      exact ⟨p, (mem_atomPieces_iff a p).mpr (Or.inr ⟨d, hd, hp⟩), ht⟩

/-- The excess of a base component is the sum of the lower component excesses and the
third-stage excesses (§3.3.3 [`sec:interface-components`]). -/
theorem interfaceProposedGroupEnergy_eq (a : Atom) :
    interfaceProposedGroupEnergy a =
      (∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        historyComponentExcess a.history.lower C) +
      ∑ d ∈ a.history.verticalDefects, (axisTorusDefectExcess d : ℝ) := by
  unfold interfaceProposedGroupEnergy interfaceBaseFootprintComponents
  simp only
  have hmem : ∀ x : InterfaceBaseObject a.history.lower a.history.verticalDefects,
      x ∈ a.component.supp := a.everyMemberBelongs
  simp only [hmem, if_true]
  rw [Fintype.sum_sum_type]
  congr 1
  rw [← Finset.sum_coe_sort a.history.verticalDefects]
  apply Finset.sum_congr rfl
  intro d _
  simp only [interfaceBaseObjectExcess, Sum.elim_inr]
  exact (axisTorusDefectExcess_eq d.1).symm

/-- At most `75 E_{1,2} + 38 E_3` pieces. -/
theorem atomPieces_card_le (a : Atom) :
    ((atomPieces a).card : ℝ) ≤
      75 * (∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        historyComponentExcess a.history.lower C) +
      38 * ∑ d ∈ a.history.verticalDefects, (axisTorusDefectExcess d : ℝ) := by
  have h1 : (atomLowerPieces a).card ≤
      ∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        (lowerPieces a.history.lower C).card := Finset.card_biUnion_le
  have h2 : (atomVerticalPieces a).card ≤
      ∑ d ∈ a.history.verticalDefects.attach,
        (thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)).card := Finset.card_biUnion_le
  have h3 : (atomPieces a).card ≤ (atomLowerPieces a).card + (atomVerticalPieces a).card :=
    Finset.card_union_le _ _
  have hlow : (∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        ((lowerPieces a.history.lower C).card : ℝ)) ≤
      75 * ∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        historyComponentExcess a.history.lower C := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun C _ => lowerPieces_card_le a.history.lower C
  have hvert : (∑ d ∈ a.history.verticalDefects.attach,
        ((thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)).card : ℝ)) ≤
      38 * ∑ d ∈ a.history.verticalDefects, (axisTorusDefectExcess d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_attach a.history.verticalDefects]
    apply Finset.sum_le_sum
    intro d _
    have e1 := thirdStagePieces_card_le_support φ.1 d.1
    have e2 := interfacePerturbedMixedEnvelopes_verticalDefectPieceBound d.1
    have : (thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)).card ≤
        38 * axisTorusDefectExcess d.1 := e1.trans e2
    exact_mod_cast this
  have : ((atomPieces a).card : ℝ) ≤ (∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        ((lowerPieces a.history.lower C).card : ℝ)) +
      ∑ d ∈ a.history.verticalDefects.attach,
        ((thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)).card : ℝ) := by
    have := h3.trans (Nat.add_le_add h1 h2)
    exact_mod_cast this
  linarith

/-- In terms of the excess `E` of the base component, at most `75 E` pieces. -/
theorem atomPieces_card_le_energy (a : Atom) :
    ((atomPieces a).card : ℝ) ≤ 75 * interfaceProposedGroupEnergy a := by
  have h := atomPieces_card_le a
  rw [interfaceProposedGroupEnergy_eq]
  have h3 : (0 : ℝ) ≤ ∑ d ∈ a.history.verticalDefects, (axisTorusDefectExcess d : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

/-- Every tile lies in at most `75 = 50 + 25` pieces of the cover of one base component. -/
theorem atomPieces_mult_le (a : Atom) (t : PeriodicTile n Θ₁ Θ₂) :
    ((atomPieces a).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤ 75 := by
  have hG := referenceGraph φ hφ
  unfold atomPieces
  rw [Finset.filter_union]
  refine le_trans (Finset.card_union_le _ _) ?_
  have hlow : ((atomLowerPieces a).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤ 50 := by
    unfold atomLowerPieces
    rw [Finset.filter_biUnion]
    refine le_trans Finset.card_biUnion_le ?_
    refine le_trans (Finset.sum_le_sum fun C _ => lowerPieces_mult_le a.history.lower C t) ?_
    set Cs := (Finset.univ : Finset (historyOverlapGraph a.history.lower).ConnectedComponent).filter
      fun C => t ∈ faceTile n Θ₁ Θ₂ '' historyFootprint a.history.lower C with hCs
    have hsum : (∑ C : (historyOverlapGraph a.history.lower).ConnectedComponent,
        (if t ∈ faceTile n Θ₁ Θ₂ '' historyFootprint a.history.lower C then 50 else 0)) =
        50 * Cs.card := by
      rw [hCs, Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      split_ifs <;> simp
    have hle : Cs.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro C hC D hD
      by_contra hne
      obtain ⟨-, hC'⟩ := Finset.mem_filter.mp hC
      obtain ⟨-, hD'⟩ := Finset.mem_filter.mp hD
      exact Set.disjoint_left.mp (lower_tiles_disjoint a.history.lower hne) hC' hD'
    rw [hsum]; omega
  have hvert : ((atomVerticalPieces a).filter fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤
      25 := by
    unfold atomVerticalPieces
    rw [Finset.filter_biUnion]
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ d ∈ a.history.verticalDefects.attach,
        ((thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)).filter
          fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤
        if t ∈ faceTile n Θ₁ Θ₂ '' axisReferenceFootprint 2 φ.1
          (nbhd2 (axisSupportLift 2 d.1.support)) then 1 else 0 := by
      intro d _
      split_ifs with ht
      · apply Finset.card_le_one.mpr
        intro p hp p' hp'
        obtain ⟨hp, hpt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp', hpt'⟩ := Finset.mem_filter.mp hp'
        exact thirdStagePieces_tile_unique hφ hG hp hp' hpt hpt'
      · have : ((thirdStagePieces φ.1 (axisDefectStackCoverSlots d.1)).filter
            fun p => t ∈ projectedPieceTiles n Θ₁ Θ₂ p) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro p hp hpt
          apply ht
          rw [vertical_footprint_tiles hφ hG d.1 (a.history.verticalNonempty d.1 d.2)]
          exact Set.mem_iUnion₂.mpr ⟨p, hp, hpt⟩
        rw [this]; simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_attach a.history.verticalDefects (fun d =>
      if t ∈ faceTile n Θ₁ Θ₂ '' axisReferenceFootprint 2 φ.1
        (nbhd2 (axisSupportLift 2 d.support)) then 1 else 0)]
    rw [← Finset.card_filter]
    exact vertical_tile_defect_count_le hφ a.history.verticalDefects a.history.verticalSeparated
      a.history.verticalNonempty t
  omega

/-- The rows of the cover of a base component lie in the reference and project injectively. -/
theorem atomPieces_rows (a : Atom) {p : StackCoverPiece} (hp : p ∈ atomPieces a)
    {J : StraightRow} (hJ : p = .inr J) :
    (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  have hG := referenceGraph φ hφ
  rcases (mem_atomPieces_iff a p).mp hp with ⟨C, hpC⟩ | ⟨d, hd, hpd⟩
  · exact lowerPieces_rows a.history.lower C hpC hJ
  · exact thirdStagePieces_rows hφ hG hpd hJ

end
end TiltedIsing.Impl.Interface
end
