-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedExpanded
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryChanges
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockReadback
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySpinUnion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestriction

/-! # Isolation and reinsertion of the actual expanded history blocks

The disjoint, independently insertable subfamilies here are the overlap
blocks of the expanded footprints in Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Blocks" => auxiliaryHistoryExpandedComponents X
local notation "Q" => auxiliaryHistoryExpandedFootprint

/-- A nonempty history consisting of one expanded overlap block. -/
abbrev AuxiliaryNormalizedBlock (S : InterfaceMatchingSector) :=
  {X : AuxiliaryInterfaceHistory S // auxiliaryHistoryExpandedComponents X = {Finset.univ}}

/-- Isolating one expanded block leaves a connected expanded overlap graph. -/
theorem auxiliaryIsolatedBlock_expandedConnected
    (K : Finset (AuxiliaryHistoryBaseComponent X)) (hK : K ∈ Blocks) :
    (overlapGraph (Q (auxiliaryRestrictedHistory X (· ∈ K) hS))).Connected :=
  (auxiliaryRestrictedExpandedGraphIso X (· ∈ K) hS).connected_iff.mpr
    ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1 K hK).2

private theorem overlapGraph_mixedComponents_eq_singleton
    {A D : Type} [Fintype A] [DecidableEq A] [DecidableEq D] (f : A → Finset D)
    (h : (overlapGraph f).Connected) : mixedComponents f Finset.univ = {Finset.univ} := by
  symm
  apply overlapPartition_unique
  refine ⟨by simp, ?_, ?_⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.mp hB
    have : Nonempty A := h.nonempty
    exact ⟨Finset.univ_nonempty, (overlapGraphUnivIso f).connected_iff.mpr h⟩
  · intro B hB B' hB' hne
    exact (hne ((Finset.mem_singleton.mp hB).trans (Finset.mem_singleton.mp hB').symm)).elim

/-- Isolate an actual expanded block as an admissible one-block auxiliary history. -/
def auxiliaryIsolatedBlock (K : ↥Blocks) : AuxiliaryNormalizedBlock S :=
  ⟨auxiliaryRestrictedHistory X (· ∈ K.val) hS, by
    exact overlapGraph_mixedComponents_eq_singleton _
      (auxiliaryIsolatedBlock_expandedConnected X hS K.val K.2)⟩

/-- The isolated block's expanded window is exactly the original block's window. -/
theorem auxiliaryIsolatedBlock_window (K : ↥Blocks) :
    auxiliaryHistoryExpandedFaces (auxiliaryIsolatedBlock X hS K).val =
      K.val.biUnion (Q X) := by
  rw [auxiliaryIsolatedBlock, auxiliaryRestrictedExpandedFaces]
  simp

/-- Two distinct actual expanded blocks give distinct isolated histories. -/
theorem auxiliaryIsolatedBlock_injective :
    Function.Injective (auxiliaryIsolatedBlock X hS) := by
  intro K L he
  let a : {J : Finset (Finset (AuxiliaryHistoryBaseComponent X)) // J ⊆ Blocks} :=
    ⟨{K.val}, Finset.singleton_subset_iff.mpr K.2⟩
  let b : {J : Finset (Finset (AuxiliaryHistoryBaseComponent X)) // J ⊆ Blocks} :=
    ⟨{L.val}, Finset.singleton_subset_iff.mpr L.2⟩
  have hI := congrArg (fun B : AuxiliaryNormalizedBlock S => B.val.history.interface) he
  have hEq (J : ↥Blocks) :
      (fun C => ∃ D ∈ ({J.val} : Finset (Finset (AuxiliaryHistoryBaseComponent X))), C ∈ D) =
        (· ∈ J.val) := by
    funext C
    simp
  have hab : a = b := by
    apply auxiliarySelectedInterface_injective X hS
    dsimp [a, b]
    rw [hEq K, hEq L]
    exact hI
  exact Subtype.ext (Finset.singleton_inj.mp (congrArg Subtype.val hab))

/-- A selected expanded block is disjoint from the rest of the restricted history. -/
theorem auxiliaryBlock_complement_disjoint (K : ↥Blocks) :
    Disjoint (auxiliaryHistoryExpandedFaces (auxiliaryRestrictedHistory X (· ∈ K.val) hS))
      (auxiliaryHistoryExpandedFaces (auxiliaryRestrictedHistory X (· ∉ K.val) hS)) := by
  rw [auxiliaryRestrictedExpandedFaces, auxiliaryRestrictedExpandedFaces]
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨A, hA, hqa⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨B, hB, hqb⟩ := Finset.mem_biUnion.mp hq'
  have filter_kept (p : AuxiliaryHistoryBaseComponent X → Prop) (C : AuxiliaryHistoryBaseComponent X)
      (hC : C ∈ Finset.univ.filter p) : p C :=
    (Finset.mem_filter.mp hC).2
  have hAK : A ∈ K.val := filter_kept (· ∈ K.val) A hA
  have hBK : B ∉ K.val := filter_kept (· ∉ K.val) B hB
  have hp := auxiliaryHistoryExpandedComponents_isOverlapPartition X
  have hBAll : B ∈ Finset.univ := Finset.mem_univ _
  rw [← hp.1] at hBAll
  obtain ⟨L, hL, hBL⟩ := Finset.mem_biUnion.mp hBAll
  have hne : K.val ≠ L := fun h => hBK (h.symm ▸ hBL)
  exact Finset.disjoint_left.mp (hp.2.2 K.2 hL hne A hAK B hBL).2 hqa hqb

/-- Independent binary reassembly of complementary selections recovers the original history. -/
theorem auxiliaryUnionHistory_restrictions (keep : AuxiliaryHistoryBaseComponent X → Prop)
    (h : Disjoint (auxiliaryHistoryExpandedFaces (auxiliaryRestrictedHistory X keep hS))
      (auxiliaryHistoryExpandedFaces (auxiliaryRestrictedHistory X (fun C => ¬ keep C) hS))) :
    auxiliaryUnionHistory (auxiliaryRestrictedHistory X keep hS)
        (auxiliaryRestrictedHistory X (fun C => ¬ keep C) hS) h hS = X := by
  apply auxiliaryHistory_interface_injective S
  funext c
  let r := auxiliaryReference S c
  have hUnion := auxiliaryUnionInterface_change_iff (auxiliaryRestrictedHistory X keep hS)
    (auxiliaryRestrictedHistory X (fun C => ¬ keep C) hS) h hS c
  have hpos := auxiliaryRestrictedInterface_changed_iff X hS keep c
  have hneg := auxiliaryRestrictedInterface_changed_iff X hS (fun C => ¬ keep C) c
  have hall := auxiliaryRestrictedInterface_changed_iff X hS (fun _ => True) c
  rw [auxiliaryRestrictedInterface_all X] at hall
  have he : auxiliaryUnionInterface _ _ h hS c ≠ r ↔ X.history.interface c ≠ r := by
    rw [hUnion, hall]
    change (cylInterfaceRestrictedInterface X.history keep c ≠ r ∨
      cylInterfaceRestrictedInterface X.history (fun C => ¬ keep C) c ≠ r) ↔ _
    rw [hpos, hneg]
    constructor
    · rintro (⟨C, _, hC⟩ | ⟨C, _, hC⟩) <;> exact ⟨C, trivial, hC⟩
    · rintro ⟨C, _, hC⟩
      by_cases hC' : keep C
      · exact Or.inl ⟨C, hC', hC⟩
      · exact Or.inr ⟨C, hC', hC⟩
  have bool_eq (a b r : Bool) (h : a ≠ r ↔ b ≠ r) : a = b := by
    cases a <;> cases b <;> cases r <;> simp_all
  exact bool_eq _ _ _ he

/-- An actual overlap block and its disjoint complement insert back into the original history. -/
theorem auxiliaryUnionHistory_isolatedBlock (K : ↥Blocks) :
    auxiliaryUnionHistory (auxiliaryIsolatedBlock X hS K).val
        (auxiliaryRestrictedHistory X (· ∉ K.val) hS)
        (auxiliaryBlock_complement_disjoint X hS K) hS = X :=
  auxiliaryUnionHistory_restrictions X hS (· ∈ K.val) (auxiliaryBlock_complement_disjoint X hS K)

end
end TiltedIsing.Impl.Interface
