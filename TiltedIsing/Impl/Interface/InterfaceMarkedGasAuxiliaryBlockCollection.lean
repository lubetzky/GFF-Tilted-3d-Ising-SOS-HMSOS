-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockIsolation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySpinUnion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestriction
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Finite collections of normalized auxiliary blocks -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

/-- The finite collection of normalized histories carried by an auxiliary history. -/
def auxiliaryNormalizedBlocks (X : AuxiliaryInterfaceHistory S) :
    Finset (AuxiliaryNormalizedBlock S) :=
  (auxiliaryHistoryExpandedComponents X).attach.image (auxiliaryIsolatedBlock X hS)

theorem mem_auxiliaryNormalizedBlocks_iff (X : AuxiliaryInterfaceHistory S)
    (B : AuxiliaryNormalizedBlock S) :
    B ∈ auxiliaryNormalizedBlocks hS X ↔ ∃ K, auxiliaryIsolatedBlock X hS K = B := by
  simp [auxiliaryNormalizedBlocks]

/-- The history's expanded window is the union of its normalized blocks' windows. -/
theorem auxiliaryNormalizedBlocks_window (X : AuxiliaryInterfaceHistory S) :
    (auxiliaryNormalizedBlocks hS X).biUnion
        (fun B => auxiliaryHistoryExpandedFaces B.val) = auxiliaryHistoryExpandedFaces X := by
  have hcover := (auxiliaryHistoryExpandedComponents_isOverlapPartition X).1
  ext q
  constructor
  · intro hq
    obtain ⟨B, hB, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨K, rfl⟩ := (mem_auxiliaryNormalizedBlocks_iff hS X B).mp hB
    rw [auxiliaryIsolatedBlock_window] at hq
    obtain ⟨C, _, hc⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hc⟩
  · intro hq
    obtain ⟨C, hc, hq⟩ := Finset.mem_biUnion.mp hq
    rw [← hcover] at hc
    obtain ⟨K, hK, hCK⟩ := Finset.mem_biUnion.mp hc
    let B := auxiliaryIsolatedBlock X hS ⟨K, hK⟩
    refine Finset.mem_biUnion.mpr ⟨B, (mem_auxiliaryNormalizedBlocks_iff hS X B).mpr ⟨_, rfl⟩, ?_⟩
    change q ∈ auxiliaryHistoryExpandedFaces (auxiliaryIsolatedBlock X hS ⟨K, hK⟩).val
    rw [auxiliaryIsolatedBlock_window]
    exact Finset.mem_biUnion.mpr ⟨C, hCK, hq⟩

/-- The normalized blocks of a history are compatible in expanded reference footprints. -/
theorem auxiliaryNormalizedBlocks_pairwise (X : AuxiliaryInterfaceHistory S) :
    (↑(auxiliaryNormalizedBlocks hS X) : Set (AuxiliaryNormalizedBlock S)).Pairwise
      (fun A B => Disjoint (auxiliaryHistoryExpandedFaces A.val) (auxiliaryHistoryExpandedFaces B.val)) := by
  intro A hA B hB hne
  obtain ⟨K, rfl⟩ := (mem_auxiliaryNormalizedBlocks_iff hS X A).mp hA
  obtain ⟨L, rfl⟩ := (mem_auxiliaryNormalizedBlocks_iff hS X B).mp hB
  rw [auxiliaryIsolatedBlock_window, auxiliaryIsolatedBlock_window]
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨C, hCK, hqC⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨D, hDL, hqD⟩ := Finset.mem_biUnion.mp hq'
  have hKL : K.val ≠ L.val := fun he => hne (congrArg _ (Subtype.ext he))
  exact Finset.disjoint_left.mp
    ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.2 K.2 L.2 hKL C hCK D hDL).2 hqC hqD

/-- Changes in a history are exactly the changes recorded in its isolated normalized blocks. -/
theorem auxiliaryNormalizedBlocks_change_iff (X : AuxiliaryInterfaceHistory S) (c : Cube) :
    X.history.interface c ≠ auxiliaryReference S c ↔
      ∃ B ∈ auxiliaryNormalizedBlocks hS X, B.val.history.interface c ≠ auxiliaryReference S c := by
  have hall := auxiliaryRestrictedInterface_changed_iff X hS (fun _ => True) c
  rw [auxiliaryRestrictedInterface_all X] at hall
  constructor
  · intro hC
    obtain ⟨C, _, hC⟩ := hall.mp hC
    have hc : C ∈ Finset.univ := Finset.mem_univ _
    rw [← (auxiliaryHistoryExpandedComponents_isOverlapPartition X).1] at hc
    obtain ⟨K, hK, hCK⟩ := Finset.mem_biUnion.mp hc
    refine ⟨auxiliaryIsolatedBlock X hS ⟨K, hK⟩, (mem_auxiliaryNormalizedBlocks_iff hS X _).mpr ⟨_, rfl⟩, ?_⟩
    exact (auxiliaryRestrictedInterface_changed_iff X hS (· ∈ K) c).mpr ⟨C, hCK, hC⟩
  · rintro ⟨B, hB, hC⟩
    obtain ⟨K, rfl⟩ := (mem_auxiliaryNormalizedBlocks_iff hS X B).mp hB
    obtain ⟨C, _, h'⟩ := (auxiliaryRestrictedInterface_changed_iff X hS (· ∈ K.val) c).mp hC
    exact hall.mpr ⟨C, trivial, h'⟩

/-- The finite collection of normalized blocks determines the actual auxiliary history. -/
theorem auxiliaryNormalizedBlocks_injective :
    Function.Injective (auxiliaryNormalizedBlocks hS : AuxiliaryInterfaceHistory S → _) := by
  intro X Y hXY
  apply auxiliaryHistory_interface_injective S
  funext c
  have h : X.history.interface c ≠ auxiliaryReference S c ↔
      Y.history.interface c ≠ auxiliaryReference S c := by
    rw [auxiliaryNormalizedBlocks_change_iff hS X, auxiliaryNormalizedBlocks_change_iff hS Y, hXY]
  have bool_eq (a b r : Bool) (he : a ≠ r ↔ b ≠ r) : a = b := by
    cases a <;> cases b <;> cases r <;> simp_all
  exact bool_eq _ _ _ h

/-- Extracting the normalized blocks of a binary insertion gives exactly the
union of the two original normalized collections. -/
theorem auxiliaryNormalizedBlocks_union (X Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y)) :
    auxiliaryNormalizedBlocks hS (auxiliaryUnionHistory X Y h hS) =
      auxiliaryNormalizedBlocks hS X ∪ auxiliaryNormalizedBlocks hS Y := by
  let Z := auxiliaryUnionHistory X Y h hS
  let f := auxiliaryUnionExpandedBlock_left X Y h hS
  let g := auxiliaryUnionExpandedBlock_right X Y h hS
  have hL (A : ↥(auxiliaryHistoryExpandedComponents X)) :
      ∃ hA : f A.val ∈ auxiliaryHistoryExpandedComponents Z,
        auxiliaryIsolatedBlock Z hS ⟨f A.val, hA⟩ = auxiliaryIsolatedBlock X hS A := by
    have hA : f A.val ∈ auxiliaryHistoryExpandedComponents Z := by
      rw [auxiliaryUnionExpandedComponents]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ A.2)
    refine ⟨hA, Subtype.ext (auxiliaryHistory_interface_injective S ?_)⟩
    change cylInterfaceRestrictedInterface Z.history (· ∈ f A.val) =
      cylInterfaceRestrictedInterface X.history (· ∈ A.val)
    have he : (fun C => C ∈ f A.val) = auxiliaryUnionSelectionLeft X Y h hS (· ∈ A.val) := by
      funext C
      apply propext
      simp only [auxiliaryUnionExpandedBlock_left, Finset.mem_map, Function.Embedding.coeFn_mk,
        auxiliaryUnionSelectionLeft, f]
      exact ⟨fun ⟨D, hD, hE⟩ => ⟨D, hE, hD⟩, fun ⟨D, hE, hD⟩ => ⟨D, hD, hE⟩⟩
    rw [he]
    exact auxiliaryUnionRestrictedInterface_left X Y h hS _
  have hR (B : ↥(auxiliaryHistoryExpandedComponents Y)) :
      ∃ hB : g B.val ∈ auxiliaryHistoryExpandedComponents Z,
        auxiliaryIsolatedBlock Z hS ⟨g B.val, hB⟩ = auxiliaryIsolatedBlock Y hS B := by
    have hB : g B.val ∈ auxiliaryHistoryExpandedComponents Z := by
      rw [auxiliaryUnionExpandedComponents]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ B.2)
    refine ⟨hB, Subtype.ext (auxiliaryHistory_interface_injective S ?_)⟩
    change cylInterfaceRestrictedInterface Z.history (· ∈ g B.val) =
      cylInterfaceRestrictedInterface Y.history (· ∈ B.val)
    have he : (fun C => C ∈ g B.val) = auxiliaryUnionSelectionRight X Y h hS (· ∈ B.val) := by
      funext C
      apply propext
      simp only [auxiliaryUnionExpandedBlock_right, Finset.mem_map, Function.Embedding.coeFn_mk,
        auxiliaryUnionSelectionRight, g]
      exact ⟨fun ⟨D, hD, hE⟩ => ⟨D, hE, hD⟩, fun ⟨D, hE, hD⟩ => ⟨D, hD, hE⟩⟩
    rw [he]
    exact auxiliaryUnionRestrictedInterface_right X Y h hS _
  ext C
  simp only [Finset.mem_union, mem_auxiliaryNormalizedBlocks_iff]
  constructor
  · rintro ⟨⟨K, hK⟩, rfl⟩
    change K ∈ auxiliaryHistoryExpandedComponents (auxiliaryUnionHistory X Y h hS) at hK
    rw [auxiliaryUnionExpandedComponents] at hK
    rcases Finset.mem_union.mp hK with hA | hB
    · obtain ⟨A, hAmem, rfl⟩ := Finset.mem_image.mp hA
      exact Or.inl ⟨⟨A, hAmem⟩, (hL ⟨A, hAmem⟩).choose_spec.symm⟩
    · obtain ⟨B, hBmem, rfl⟩ := Finset.mem_image.mp hB
      exact Or.inr ⟨⟨B, hBmem⟩, (hR ⟨B, hBmem⟩).choose_spec.symm⟩
  · rintro (⟨A, rfl⟩ | ⟨B, rfl⟩)
    · obtain ⟨hA, he⟩ := hL A
      exact ⟨⟨f A.val, hA⟩, he⟩
    · obtain ⟨hB, he⟩ := hR B
      exact ⟨⟨g B.val, hB⟩, he⟩

/-- Extracting the components of an already normalized history returns that one block. -/
theorem auxiliaryNormalizedBlocks_singleton (B : AuxiliaryNormalizedBlock S) :
    auxiliaryNormalizedBlocks hS B.val = {B} := by
  have hU : Finset.univ ∈ auxiliaryHistoryExpandedComponents B.val := by rw [B.2]; simp
  let K : ↥(auxiliaryHistoryExpandedComponents B.val) := ⟨Finset.univ, hU⟩
  have he : auxiliaryIsolatedBlock B.val hS K = B := by
    apply Subtype.ext
    apply auxiliaryHistory_interface_injective S
    have hp : (fun C => C ∈ K.val) = (fun _ => True) := by
      funext C
      simp [K]
    change cylInterfaceRestrictedInterface B.val.history (· ∈ K.val) = B.val.history.interface
    rw [hp, auxiliaryRestrictedInterface_all]
  ext D
  rw [mem_auxiliaryNormalizedBlocks_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨J, rfl⟩
    have hJ : J.val ∈ {Finset.univ} := cast (congrArg (fun F => J.val ∈ F) B.2) J.2
    rw [Finset.mem_singleton] at hJ
    rw [show J = K from Subtype.ext hJ]
    exact he
  · rintro rfl
    exact ⟨K, he⟩

/-- The empty auxiliary history produces no normalized block. -/
theorem auxiliaryNormalizedBlocks_empty :
    auxiliaryNormalizedBlocks hS (auxiliaryEmptyHistory S hS) = ∅ := by
  let X := auxiliaryEmptyHistory S hS
  have hEmpty (C : AuxiliaryHistoryBaseComponent X) : False := by
    obtain ⟨d, _⟩ := C.nonempty_supp
    rcases d with c | d
    · obtain ⟨a, _⟩ := c.nonempty_supp
      rcases a with a | a
      · exact Finset.notMem_empty a.val a.2
      · exact Finset.notMem_empty a.val a.2
    · exact Finset.notMem_empty d.val d.2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨K, _⟩ := (mem_auxiliaryNormalizedBlocks_iff hS X B).mp hB
  obtain ⟨C, _⟩ := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1 K.val K.2).1
  exact hEmpty C

/-- A compatible finite collection of normalized histories on a matching cylinder. -/
abbrev AuxiliaryCompatibleBlocks (S : InterfaceMatchingSector) :=
  {F : Finset (AuxiliaryNormalizedBlock S) //
    (↑F : Set (AuxiliaryNormalizedBlock S)).Pairwise
      (fun A B => Disjoint (auxiliaryHistoryExpandedFaces A.val) (auxiliaryHistoryExpandedFaces B.val))}

/-- Every compatible finite collection of normalized blocks inserts on the actual cylinder. -/
theorem auxiliaryNormalizedBlocks_exists (F : AuxiliaryCompatibleBlocks S) :
    ∃ X, auxiliaryNormalizedBlocks hS X = F.val := by
  obtain ⟨F, hp⟩ := F
  change ∃ X, auxiliaryNormalizedBlocks hS X = F
  induction F using Finset.induction_on with
  | empty => exact ⟨auxiliaryEmptyHistory S hS, auxiliaryNormalizedBlocks_empty hS⟩
  | @insert B F hB ih =>
    have hf : (↑F : Set (AuxiliaryNormalizedBlock S)).Pairwise
        (fun A D => Disjoint (auxiliaryHistoryExpandedFaces A.val) (auxiliaryHistoryExpandedFaces D.val)) :=
      hp.mono (fun _ ha => Finset.mem_insert_of_mem ha)
    obtain ⟨Y, hY⟩ := ih hf
    have hd : Disjoint (auxiliaryHistoryExpandedFaces B.val) (auxiliaryHistoryExpandedFaces Y) := by
      rw [← auxiliaryNormalizedBlocks_window hS Y, hY]
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨D, hDF, hD⟩ := Finset.mem_biUnion.mp hq'
      exact Finset.disjoint_left.mp (hp (Finset.mem_insert_self B F)
        (Finset.mem_insert_of_mem hDF) (fun he => hB (he.symm ▸ hDF))) hq hD
    refine ⟨auxiliaryUnionHistory B.val Y hd hS, ?_⟩
    rw [auxiliaryNormalizedBlocks_union, auxiliaryNormalizedBlocks_singleton, hY, Finset.singleton_union]

/-- Active auxiliary histories are equivalent to compatible finite collections of
their independent normalized overlap blocks. -/
def auxiliaryNormalizedBlocksEquiv :
    AuxiliaryInterfaceHistory S ≃ AuxiliaryCompatibleBlocks S :=
  Equiv.ofBijective
    (fun X => ⟨auxiliaryNormalizedBlocks hS X, auxiliaryNormalizedBlocks_pairwise hS X⟩)
    ⟨fun _ _ he => auxiliaryNormalizedBlocks_injective hS (congrArg Subtype.val he), by
      intro F
      obtain ⟨X, hX⟩ := auxiliaryNormalizedBlocks_exists hS F
      exact ⟨X, Subtype.ext hX⟩⟩

end
end TiltedIsing.Impl.Interface
