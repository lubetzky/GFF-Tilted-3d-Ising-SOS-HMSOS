-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockCollection
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks

/-! # Interaction marks on normalized auxiliary block collections -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

variable {S : InterfaceMatchingSector}
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
  (X : AuxiliaryInterfaceHistory S)

local notation "Blocks" => auxiliaryHistoryExpandedComponents X

/-- Replace each actual block index by the history it specifies in isolation. -/
def auxiliaryIsolatedBlockEmbedding : ↥Blocks ↪ AuxiliaryNormalizedBlock S :=
  ⟨auxiliaryIsolatedBlock X hS, auxiliaryIsolatedBlock_injective X hS⟩

/-- Read an actual subfamily as its finite set of isolated histories. -/
def auxiliaryNormalizeSubfamily (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) :
    Finset (AuxiliaryNormalizedBlock S) :=
  (J.subtype (· ∈ Blocks)).map (auxiliaryIsolatedBlockEmbedding hS X)

theorem mem_auxiliaryNormalizeSubfamily
    (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) (B : AuxiliaryNormalizedBlock S) :
    B ∈ auxiliaryNormalizeSubfamily hS X J ↔
      ∃ K : ↥Blocks, K.val ∈ J ∧ auxiliaryIsolatedBlock X hS K = B := by
  simp only [auxiliaryNormalizeSubfamily, Finset.mem_map, Finset.mem_subtype,
    auxiliaryIsolatedBlockEmbedding, Function.Embedding.coeFn_mk]

/-- Normalization preserves the number of blocks in an actual subfamily. -/
theorem auxiliaryNormalizeSubfamily_card
    (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) (hJ : J ⊆ Blocks) :
    (auxiliaryNormalizeSubfamily hS X J).card = J.card := by
  unfold auxiliaryNormalizeSubfamily
  rw [Finset.card_map, ← Finset.card_map (f := Function.Embedding.subtype (· ∈ Blocks)),
    Finset.subtype_map_of_mem hJ]

/-- Subfamily normalization is injective on actual block subfamilies. -/
theorem auxiliaryNormalizeSubfamily_injOn :
    Set.InjOn (auxiliaryNormalizeSubfamily hS X) (↑(Blocks).powerset : Set _) := by
  intro A hA B hB he
  change A ∈ (Blocks).powerset at hA
  change B ∈ (Blocks).powerset at hB
  have hA' := Finset.mem_powerset.mp hA
  have hB' := Finset.mem_powerset.mp hB
  have hem := Finset.map_injective _ he
  rw [← Finset.subtype_map_of_mem hA', ← Finset.subtype_map_of_mem hB', hem]

/-- Taking all subfamilies before or after normalization gives the same finite collection. -/
theorem auxiliaryNormalizeSubfamily_powerset
    (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) :
    J.powerset.image (auxiliaryNormalizeSubfamily hS X) =
      (auxiliaryNormalizeSubfamily hS X J).powerset := by
  ext A
  rw [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, rfl⟩ C hC
    obtain ⟨K, hK, he⟩ := (mem_auxiliaryNormalizeSubfamily hS X B C).mp hC
    exact (mem_auxiliaryNormalizeSubfamily hS X J C).mpr ⟨K, Finset.mem_powerset.mp hB hK, he⟩
  · intro hA
    let B := J.filter fun K => ∃ hK : K ∈ Blocks, auxiliaryIsolatedBlock X hS ⟨K, hK⟩ ∈ A
    refine ⟨B, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext C
    rw [mem_auxiliaryNormalizeSubfamily]
    constructor
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hK).2
      exact h
    · intro hC
      obtain ⟨K, hK, he⟩ := (mem_auxiliaryNormalizeSubfamily hS X J C).mp (hA hC)
      exact ⟨K, Finset.mem_filter.mpr ⟨hK, K.2, he.symm ▸ hC⟩, he⟩

/-- The full family normalizes to the extracted block collection. -/
theorem auxiliaryNormalizeSubfamily_all :
    auxiliaryNormalizeSubfamily hS X Blocks = auxiliaryNormalizedBlocks hS X := by
  ext B
  rw [mem_auxiliaryNormalizeSubfamily, mem_auxiliaryNormalizedBlocks_iff]
  exact ⟨fun ⟨K, _, he⟩ => ⟨K, he⟩, fun ⟨K, he⟩ => ⟨K, K.2, he⟩⟩

/-- A nonempty subfamily of the actual blocks is exactly a nonempty subfamily
of the corresponding normalized blocks. -/
def auxiliaryNormalizedSubfamilyEquiv :
    AuxiliaryInteractionSupport X ≃
      ↥((auxiliaryNormalizedBlocks hS X).powerset.erase ∅) :=
  Equiv.ofBijective (fun J => ⟨auxiliaryNormalizeSubfamily hS X J.val, by
    have hj := Finset.mem_erase.mp J.2
    have hj' : J.val ⊆ Blocks := Finset.mem_powerset.mp hj.2
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · have he := auxiliaryNormalizeSubfamily_card hS X J.val hj'
      intro hempty
      rw [hempty, Finset.card_empty] at he
      exact hj.1 (Finset.card_eq_zero.mp he.symm)
    · rw [← auxiliaryNormalizeSubfamily_all hS X, ← auxiliaryNormalizeSubfamily_powerset hS X Blocks]
      exact Finset.mem_image_of_mem _ hj.2⟩) (by
    constructor
    · intro A B he
      exact Subtype.ext ((auxiliaryNormalizeSubfamily_injOn hS X) (Finset.mem_erase.mp A.2).2
        (Finset.mem_erase.mp B.2).2 (congrArg Subtype.val he))
    · intro A
      have ha := Finset.mem_erase.mp A.2
      let Z := A.val
      have hm : Z ∈ (auxiliaryNormalizedBlocks hS X).powerset := ha.2
      rw [← auxiliaryNormalizeSubfamily_all hS X, ← auxiliaryNormalizeSubfamily_powerset hS X Blocks] at hm
      obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp hm
      have hne : J ≠ ∅ := by
        rintro rfl
        apply ha.1
        change Z = ∅
        rw [← he]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        obtain ⟨K, hK, _⟩ := (mem_auxiliaryNormalizeSubfamily hS X ∅ B).mp hB
        exact Finset.notMem_empty K.val hK
      exact ⟨⟨J, Finset.mem_erase.mpr ⟨hne, hJ⟩⟩, Subtype.ext he⟩)

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "T" => U.sectorEquiv s
local notation "ref" => auxiliaryReference T
local notation "Face" => U.family.Plaquette (some s)

/-- A normalized block's change relative to the common reference contact set. -/
def auxiliaryNormalizedBlockChange (B : AuxiliaryNormalizedBlock T) : Finset Face :=
  interfacePerturbedContactFaces U s B.val.history.interface ∆ interfacePerturbedContactFaces U s ref

/-- The contact test reads the reference and the isolated block changes. -/
def auxiliaryNormalizedContact (x : U.family.Label (some s))
    (J : Finset (AuxiliaryNormalizedBlock T)) : ℤ :=
  if ∃ p ∈ (interfacePerturbedContactFaces U s ref ∆ J.biUnion (auxiliaryNormalizedBlockChange U s)),
    p ∈ U.family.carrier (some s) x then 1 else 0

/-- The normalized interaction activity depends only on the required blocks and the label. -/
def auxiliaryNormalizedInteractionWeight (t : ℝ) (J : Finset (AuxiliaryNormalizedBlock T))
    (x : U.family.Label (some s)) : ℝ :=
  contactActivity U.family t (some s) x *
    (interfacePerturbedMobiusCoefficient (auxiliaryNormalizedContact U s x) J : ℝ)

/-- The vertical inverse step is active in this matching sector. -/
abbrev AuxiliarySectorVerticalActive (M : InterfaceMatchingSector) : Prop :=
  0 < lozengeCount M.n M.Θ₁ M.Θ₂ M.matching 2

private theorem auxiliaryNormalizeSubfamily_changes
    (hT : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (Y : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (J : Finset (Finset (AuxiliaryHistoryBaseComponent Y))) (hJ : J ⊆ auxiliaryHistoryExpandedComponents Y) :
    (auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hT Y J).biUnion (auxiliaryNormalizedBlockChange U s) =
      J.biUnion (auxiliaryIsolatedBlockChange U s Y hT) := by
  ext p
  constructor
  · intro hp
    obtain ⟨B, hB, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨K, hK, rfl⟩ := (mem_auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hT Y J B).mp hB
    exact Finset.mem_biUnion.mpr ⟨K.val, hK, hp⟩
  · intro hp
    obtain ⟨K, hK, hp⟩ := Finset.mem_biUnion.mp hp
    let K' : ↥(auxiliaryHistoryExpandedComponents Y) := ⟨K, hJ hK⟩
    let B := auxiliaryIsolatedBlock (S := U.sectorEquiv s) Y hT K'
    have hB := (mem_auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hT Y J B).mpr ⟨K', hK, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨B, hB, hp⟩

/-- Normalizing the required subfamily preserves the signed activity of each actual interaction mark. -/
theorem auxiliaryInteractionWeight_normalize
    (hT : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (Y : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (t : ℝ) (m : AuxiliaryInteractionMark U s Y) :
    auxiliaryInteractionWeight U s Y t m =
      auxiliaryNormalizedInteractionWeight U s t (auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hT Y m.1.val) m.2 := by
  let J := m.1.val
  have hJ : J ⊆ auxiliaryHistoryExpandedComponents Y :=
    Finset.mem_powerset.mp (Finset.mem_erase.mp m.1.2).2
  rw [auxiliaryInteractionWeight_eq_isolatedChanges U s Y hT t m, auxiliaryNormalizedInteractionWeight]
  congr 2
  change interfacePerturbedMobiusCoefficient _ J =
    interfacePerturbedMobiusCoefficient _ (auxiliaryNormalizeSubfamily (S := U.sectorEquiv s) hT Y J)
  unfold interfacePerturbedMobiusCoefficient
  rw [← auxiliaryNormalizeSubfamily_powerset (S := U.sectorEquiv s) hT Y J,
    Finset.sum_image ((auxiliaryNormalizeSubfamily_injOn (S := U.sectorEquiv s) hT Y).mono (Finset.powerset_mono.mpr hJ))]
  apply Finset.sum_congr rfl
  intro A hA
  have hA' : A ⊆ auxiliaryHistoryExpandedComponents Y := (Finset.mem_powerset.mp hA).trans hJ
  rw [auxiliaryNormalizeSubfamily_card (S := U.sectorEquiv s) hT Y J hJ, auxiliaryNormalizeSubfamily_card (S := U.sectorEquiv s) hT Y A hA',
    auxiliaryNormalizedContact, auxiliaryNormalizeSubfamily_changes U s hT Y A hA']

end
end TiltedIsing.Impl.Interface
