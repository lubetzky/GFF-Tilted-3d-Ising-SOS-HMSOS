-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOuterAssembly
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInsertionSeparation
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySelectedHistory
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Second inverse sorting stage of two independent auxiliary histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryUnionIntermediate X Y h
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- The intermediate patch is independent of the order of the two histories. -/
theorem auxiliaryUnionIntermediate_swap :
    T = auxiliaryUnionIntermediate Y X h.symm := by
  funext c
  exact combineCylAxisDefectFamily_congr (Finset.union_comm _ _)
    (auxiliaryOuterFamily_union_separated X Y h)
    (auxiliaryOuterFamily_union_separated Y X h.symm) c

variable (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

/-- A rebased member retains the vertical order of the original second stage. -/
theorem auxiliaryUnion_inner_rebase_antitone
    (d : CylHistoryInnerDefect Y.history.lower) :
    AntitoneIn 2 (cylSingleRebase d.val T) := by
  apply cylRebase_antitone_of_neighborhood_eq Y.history.lower.innerSeparated _
    (Finset.singleton_subset_iff.mpr d.2) (auxiliaryUnionIntermediate_orders X Y h).2
  · rw [← Y.history.lower.finalIsPatch]
    exact Y.history.lower.finalSos
  · intro a ha c hc
    obtain rfl := Finset.mem_singleton.mp ha
    exact auxiliaryOuterUnion_intermediate_eq_at_innerCollar X Y h d c hc

include hS in
/-- A rebased member retains the prescribed vertical ends. -/
theorem auxiliaryUnion_inner_rebase_verticalEnds
    (d : CylHistoryInnerDefect Y.history.lower) :
    HasVerticalEnds (cylSingleRebase d.val T) := by
  apply hasFiberEndsTwo_iff.mp
  apply hasFiberEnds_of_two_choices
    (hasFiberEndsTwo_iff.mpr (auxiliaryUnionIntermediate_valid X Y h hS).1.2)
    (hasFiberEndsTwo_iff.mpr d.val.periodicBubbleFree.2.1)
  intro c
  rw [cylSingleRebase_apply]
  split_ifs <;> simp

/-- The selected inner state of the second history rebased over the actual
union intermediate configuration. -/
def auxiliaryUnionInnerDefectRight (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect Y.history.lower) : CylAxisDefect Pₛ 1 T :=
  cylRebasedDefect d.val (auxiliaryUnionIntermediate_valid X Y h hS).1.1
    (tetris_eq_self_of_antitone 1 T ((auxiliaryUnionIntermediate_valid X Y h hS).2.2 hN)
      (auxiliaryUnionIntermediate_orders X Y h).1)
    (fun c hc => auxiliaryOuterUnion_intermediate_eq_at_innerCollar X Y h d c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (planeNoBubble_of_antitone2_ends (auxiliaryUnion_inner_rebase_antitone X Y h d)
      (auxiliaryUnion_inner_rebase_verticalEnds X Y h hS d))

/-- The selected inner state of the first history rebased over the actual
union intermediate configuration. -/
def auxiliaryUnionInnerDefectLeft (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect X.history.lower) : CylAxisDefect Pₛ 1 T :=
  cylRebasedDefect d.val (auxiliaryUnionIntermediate_valid X Y h hS).1.1
    (tetris_eq_self_of_antitone 1 T ((auxiliaryUnionIntermediate_valid X Y h hS).2.2 hN)
      (auxiliaryUnionIntermediate_orders X Y h).1)
    (fun c hc => (congrFun (auxiliaryUnionIntermediate_swap X Y h) c).trans
      (auxiliaryOuterUnion_intermediate_eq_at_innerCollar Y X h.symm d c
        (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))))
    (by
      rw [auxiliaryUnionIntermediate_swap X Y h]
      exact planeNoBubble_of_antitone2_ends (auxiliaryUnion_inner_rebase_antitone Y X h.symm d)
        (auxiliaryUnion_inner_rebase_verticalEnds Y X h.symm hS d))

/-- The rebased second-stage family for the union. An inactive direction is
the identity step and contributes the empty family. -/
def auxiliaryUnionInnerFamily : Finset (CylAxisDefect Pₛ 1 T) :=
  if hN : N₁ ≠ 0 then
    cylRebasedFamily X.history.lower.innerDefects (auxiliaryUnionInnerDefectLeft X Y h hS hN) ∪
    cylRebasedFamily Y.history.lower.innerDefects (auxiliaryUnionInnerDefectRight X Y h hS hN)
  else ∅

/-- The reassembled second-stage family is separated on the common cylinder. -/
theorem auxiliaryUnionInnerFamily_separated :
    CylAxisDefectFamilySeparated (auxiliaryUnionInnerFamily X Y h hS) := by
  unfold auxiliaryUnionInnerFamily
  split_ifs with hN
  · let f := auxiliaryUnionInnerDefectLeft X Y h hS hN
    let g := auxiliaryUnionInnerDefectRight X Y h hS hN
    intro a ha b hb hab x hx y hy
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact cylRebasedFamily_separated_of_support_eq f (fun _ => rfl)
        X.history.lower.innerSeparated a ha b hb hab x hx y hy
    · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp ha
      obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp hb
      exact auxiliaryInnerSupports_cross_separated X Y h d e x y hx hy
    · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp ha
      obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp hb
      exact auxiliaryInnerSupports_cross_separated Y X h.symm d e x y hx hy
    · exact cylRebasedFamily_separated_of_support_eq g (fun _ => rfl)
        Y.history.lower.innerSeparated a ha b hb hab x hx y hy
  · exact fun d hd => (Finset.notMem_empty d hd).elim

/-- The combined lower output reads the rebased second-stage family. -/
def auxiliaryUnionFinal : Cube → Bool :=
  combineCylAxisDefectFamily Pₛ 1 T (auxiliaryUnionInnerFamily X Y h hS)
    (auxiliaryUnionInnerFamily_separated X Y h hS)

end
end TiltedIsing.Impl.Interface
