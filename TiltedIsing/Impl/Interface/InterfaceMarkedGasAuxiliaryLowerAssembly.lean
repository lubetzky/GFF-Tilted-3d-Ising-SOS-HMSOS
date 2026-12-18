-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerAssembly
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerSum
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood

/-! # Valid lower stages and the collars of the future vertical states -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryUnionIntermediate X Y h
local notation "F" => auxiliaryUnionInnerFamily X Y h hS
local notation "R" => auxiliaryUnionFinal X Y h hS
local notation "N₀" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- Membership in the actual combined active inner family reads one original state. -/
theorem auxiliaryUnionInnerFamily_mem_iff (hN : N₁ ≠ 0) (d : CylAxisDefect Pₛ 1 T) :
    d ∈ F ↔
      (∃ a, auxiliaryUnionInnerDefectLeft X Y h hS hN a = d) ∨
      (∃ b, auxiliaryUnionInnerDefectRight X Y h hS hN b = d) := by
  rw [auxiliaryUnionInnerFamily, dite_eq_left hN, Finset.mem_union,
    cylRebasedFamily_mem_iff, cylRebasedFamily_mem_iff]

/-- The merged lower output remains a graph with the vertical ends on the common cylinder. -/
theorem auxiliaryUnionFinal_valid : CylSurface Pₛ R ∧ IsSosInputSurface R := by
  have hT := (auxiliaryUnionIntermediate_valid X Y h hS).1
  have hper : CylPeriodic Pₛ R := by
    rw [auxiliaryUnionFinal, ← auxiliaryRebase_sameReference]
    exact cylRebase_periodic_of_periodic _ _ hT.1
  have he : HasVerticalEnds R := by
    unfold auxiliaryUnionFinal
    exact cylCombine_verticalEnds hT.2 _ _
  refine ⟨⟨hper, he⟩, ?_⟩
  apply cylCombine_antitone_of_members _ _ (auxiliaryUnionIntermediate_orders X Y h).2
  intro d hd
  by_cases hN : N₁ ≠ 0
  · rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hN d).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change AntitoneIn 2 (cylSingleRebase a.val T)
      rw [auxiliaryUnionIntermediate_swap X Y h]
      exact auxiliaryUnion_inner_rebase_antitone Y X h.symm a
    · exact auxiliaryUnion_inner_rebase_antitone X Y h b
  · have he : F = ∅ := dite_eq_right hN
    exact (Finset.notMem_empty _ (he ▸ hd)).elim

/-- The first inverse sorting equation of the union, separated into active and inactive cases. -/
theorem auxiliaryUnionIntermediate_sorting :
    (N₀ ≠ 0 → tetris 0 T = ref) ∧ (N₀ = 0 → T = ref) := by
  constructor
  · intro hn
    unfold auxiliaryUnionIntermediate
    rw [← auxiliaryRebase_sameReference]
    exact cylRebase_tetris_of_support_eq _ (auxiliaryReference_tetris_self S 0 hn)
      (fun _ _ _ _ => rfl)
  · intro hn
    have hF : X.history.lower.outerDefects ∪ Y.history.lower.outerDefects = ∅ := by
      simp [(auxiliaryHistory_inactiveDefects X).1 hn, (auxiliaryHistory_inactiveDefects Y).1 hn]
    have hE : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect Pₛ 0 ref)) :=
      fun d hd => (Finset.notMem_empty d hd).elim
    funext c
    unfold auxiliaryUnionIntermediate
    rw [combineCylAxisDefectFamily_congr hF (auxiliaryOuterFamily_union_separated X Y h) hE,
      combineCylAxisDefectFamily_empty]

/-- The combined second inverse sorting equation meets the active and inactive tests. -/
theorem auxiliaryUnionFinal_sorting :
    (N₁ ≠ 0 → tetris 1 R = T) ∧ (N₁ = 0 → R = T) := by
  constructor
  · intro hn
    unfold auxiliaryUnionFinal
    rw [← auxiliaryRebase_sameReference]
    exact cylRebase_tetris_of_support_eq _ (tetris_eq_self_of_antitone 1 T
      ((auxiliaryUnionIntermediate_valid X Y h hS).2.2 hn)
      (auxiliaryUnionIntermediate_orders X Y h).1) (fun _ _ _ _ => rfl)
  · intro hn
    have hF : F = ∅ := dite_eq_right (fun he => he hn)
    have hE : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect Pₛ 1 T)) :=
      fun d hd => (Finset.notMem_empty d hd).elim
    funext c
    unfold auxiliaryUnionFinal
    rw [combineCylAxisDefectFamily_congr hF (auxiliaryUnionInnerFamily_separated X Y h hS) hE,
      combineCylAxisDefectFamily_empty]

include hS in
/-- The union retains the actual intermediate reference on the vertical collar
of the second history. -/
theorem auxiliaryUnionIntermediate_eq_at_verticalCollar
    (d : ↥Y.history.verticalDefects) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
    T c = Y.history.lower.intermediate c := by
  rw [Y.history.lower.intermediateIsPatch]
  symm
  unfold auxiliaryUnionIntermediate
  apply combineCylAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.subset_union_right
  · intro a ha hChange
    rcases Finset.mem_union.mp ha with ha | ha
    · have hX := cyl_patch_changed_spin_of_member _ X.history.lower.outerSeparated a ha c hChange
      rw [← X.history.lower.intermediateIsPatch] at hX
      exact (hX (auxiliaryVerticalCollar_foreign_lower_eq X hS Y h d
        (axisPlanePoint 2 c) hc c.2.2).1).elim
    · exact ha

private theorem auxiliaryUnionInner_states_read_right (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect Y.history.lower) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support) :
    T c = Y.history.lower.intermediate c ∧
      (auxiliaryUnionInnerDefectRight X Y h hS hN d).configuration c = d.val.configuration c := by
  refine ⟨auxiliaryOuterUnion_intermediate_eq_at_innerCollar X Y h d c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])), ?_⟩
  change cylSingleRebase d.val T c = d.val.configuration c
  rw [cylSingleRebase_apply, ite_eq_left hc]

/-- The combined lower output retains the full local graph on the vertical
collar of the second history, so its vertical defect can be inserted unchanged there. -/
theorem auxiliaryUnionFinal_eq_at_verticalCollar
    (d : ↥Y.history.verticalDefects) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
    R c = Y.history.lower.finalSurface c := by
  have hT := auxiliaryUnionIntermediate_eq_at_verticalCollar X Y h hS d c hc
  by_cases hN : N₁ ≠ 0
  · by_cases hy : ∃ a : CylHistoryInnerDefect Y.history.lower,
        axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 a.val.support
    · obtain ⟨a, ha⟩ := hy
      let g := auxiliaryUnionInnerDefectRight X Y h hS hN a
      have hg : g ∈ F := (auxiliaryUnionInnerFamily_mem_iff X Y h hS hN g).mpr (Or.inr ⟨a, rfl⟩)
      change combineCylAxisDefectFamily Pₛ 1 T F _ c = _
      rw [combineCylAxisDefectFamily_eq_on_support _ _ g hg c ha,
        (auxiliaryUnionInner_states_read_right X Y h hS hN a c ha).2,
        Y.history.lower.finalIsPatch,
        combineCylAxisDefectFamily_eq_on_support _ _ a.val a.2 c ha]
    · have hyEq : Y.history.lower.finalSurface c = Y.history.lower.intermediate c := by
        rw [Y.history.lower.finalIsPatch]
        exact combineCylAxisDefectFamily_eq_off_support _ _ _ (fun a ha hca => hy ⟨⟨a, ha⟩, hca⟩)
      rw [hyEq, ← hT]
      by_contra hn
      obtain ⟨b, hb, hChange⟩ := cyl_patch_changed_spin_member F
        (auxiliaryUnionInnerFamily_separated X Y h hS) c hn
      rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hN b).mp hb with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · change cylSingleRebase a.val T c ≠ T c at hChange
        have ha : axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 a.val.support := by
          by_contra hs
          exact hChange (by rw [cylSingleRebase_apply, ite_eq_right hs])
        have hX := auxiliaryVerticalCollar_foreign_lower_eq X hS Y h d (axisPlanePoint 2 c) hc c.2.2
        have hXT : T c = X.history.lower.intermediate c :=
          (congrFun (auxiliaryUnionIntermediate_swap X Y h) c).trans
            (auxiliaryOuterUnion_intermediate_eq_at_innerCollar Y X h.symm a c
              (mem_nbhd2_of_sqStarDist_le ha (by simp [sqStarDist_eq_supDist])))
        have hf : a.val.configuration c = X.history.lower.finalSurface c := by
          rw [X.history.lower.finalIsPatch,
            combineCylAxisDefectFamily_eq_on_support _ _ a.val a.2 c ha]
        rw [cylSingleRebase_apply, ite_eq_left ha, hXT, hf] at hChange
        exact hChange (hX.2.trans hX.1.symm)
      · change cylSingleRebase a.val T c ≠ T c at hChange
        exact hChange (by rw [cylSingleRebase_apply, ite_eq_right (fun ha => hy ⟨a, ha⟩)])
  · rw [(auxiliaryUnionFinal_sorting X Y h hS).2 (not_ne_iff.mp hN),
      Y.innerStep.1 (not_ne_iff.mp hN)]
    exact hT

/-- The combined lower output is independent of the order of the originals. -/
theorem auxiliaryUnionFinal_swap : R = auxiliaryUnionFinal Y X h.symm hS := by
  by_cases hN : N₁ ≠ 0
  · funext c
    have compare (A B : AuxiliaryInterfaceHistory S)
        (hd : Disjoint (auxiliaryHistoryExpandedFaces A) (auxiliaryHistoryExpandedFaces B))
        (d : CylHistoryInnerDefect A.history.lower)
        (hs : axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support) :
        auxiliaryUnionFinal A B hd hS c = auxiliaryUnionFinal B A hd.symm hS c := by
      let a := auxiliaryUnionInnerDefectLeft A B hd hS hN d
      let b := auxiliaryUnionInnerDefectRight B A hd.symm hS hN d
      have ha := (auxiliaryUnionInnerFamily_mem_iff A B hd hS hN a).mpr (Or.inl ⟨d, rfl⟩)
      have hb := (auxiliaryUnionInnerFamily_mem_iff B A hd.symm hS hN b).mpr (Or.inr ⟨d, rfl⟩)
      unfold auxiliaryUnionFinal
      rw [combineCylAxisDefectFamily_eq_on_support _ _ a ha c hs,
        combineCylAxisDefectFamily_eq_on_support _ _ b hb c hs]
      change cylSingleRebase d.val (auxiliaryUnionIntermediate A B hd) c =
        cylSingleRebase d.val (auxiliaryUnionIntermediate B A hd.symm) c
      rw [cylSingleRebase_apply, cylSingleRebase_apply, ite_eq_left hs, ite_eq_left hs]
    by_cases hX : ∃ d : CylHistoryInnerDefect X.history.lower,
        axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support
    · obtain ⟨d, hd⟩ := hX
      exact compare X Y h d hd
    by_cases hY : ∃ d : CylHistoryInnerDefect Y.history.lower,
        axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support
    · obtain ⟨d, hd⟩ := hY
      exact (compare Y X h.symm d hd).symm
    have off (A B : AuxiliaryInterfaceHistory S)
        (hd : Disjoint (auxiliaryHistoryExpandedFaces A) (auxiliaryHistoryExpandedFaces B))
        (hoA : ∀ d : CylHistoryInnerDefect A.history.lower,
          axisPlanePoint 1 c ∉ cylAxisSupportLift Pₛ 1 d.val.support)
        (hoB : ∀ d : CylHistoryInnerDefect B.history.lower,
          axisPlanePoint 1 c ∉ cylAxisSupportLift Pₛ 1 d.val.support) :
        auxiliaryUnionFinal A B hd hS c = auxiliaryUnionIntermediate A B hd c := by
      unfold auxiliaryUnionFinal
      apply combineCylAxisDefectFamily_eq_off_support
      intro d hm
      rcases (auxiliaryUnionInnerFamily_mem_iff A B hd hS hN d).mp hm with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact hoA a
      · exact hoB b
    rw [off X Y h (fun d hs => hX ⟨d, hs⟩) (fun d hs => hY ⟨d, hs⟩),
      off Y X h.symm (fun d hs => hY ⟨d, hs⟩) (fun d hs => hX ⟨d, hs⟩),
      auxiliaryUnionIntermediate_swap X Y h]
  · rw [(auxiliaryUnionFinal_sorting X Y h hS).2 (not_ne_iff.mp hN),
      (auxiliaryUnionFinal_sorting Y X h.symm hS).2 (not_ne_iff.mp hN),
      auxiliaryUnionIntermediate_swap X Y h]

end
end TiltedIsing.Impl.Interface
