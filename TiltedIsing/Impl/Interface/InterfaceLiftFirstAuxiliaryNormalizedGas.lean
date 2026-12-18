-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCompatibleBlocks
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedGas

/-! # Signed marks on the revised auxiliary blocks

§3.3.8 [`sec:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. Nonempty interaction subfamilies use the
revised normalized components and retain their labelled signed weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical symmDiff
noncomputable section

section Subfamilies

variable {S : InterfaceMatchingSector}
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
  (X : AuxiliaryInterfaceHistory S)

local notation "Blocks" => auxiliaryLiftFirstExpandedComponents X

/-- Replace each actual block index by the history it specifies in isolation. -/
def auxiliaryLiftFirstIsolatedBlockEmbedding : ↥Blocks ↪ AuxiliaryLiftFirstNormalizedBlock S :=
  ⟨auxiliaryLiftFirstIsolatedBlock X hS, auxiliaryLiftFirstIsolatedBlock_injective hS X⟩

/-- Read an actual subfamily as its finite set of isolated histories. -/
def auxiliaryLiftFirstNormalizeSubfamily (J : Finset (Finset (AuxiliaryLiftFirstBaseComponent X))) :
    Finset (AuxiliaryLiftFirstNormalizedBlock S) :=
  (J.subtype (· ∈ Blocks)).map (auxiliaryLiftFirstIsolatedBlockEmbedding hS X)

theorem mem_auxiliaryLiftFirstNormalizeSubfamily
    (J : Finset (Finset (AuxiliaryLiftFirstBaseComponent X))) (B : AuxiliaryLiftFirstNormalizedBlock S) :
    B ∈ auxiliaryLiftFirstNormalizeSubfamily hS X J ↔
      ∃ K : ↥Blocks, K.val ∈ J ∧ auxiliaryLiftFirstIsolatedBlock X hS K = B := by
  simp only [auxiliaryLiftFirstNormalizeSubfamily, Finset.mem_map, Finset.mem_subtype,
    auxiliaryLiftFirstIsolatedBlockEmbedding, Function.Embedding.coeFn_mk]

/-- Normalization preserves the number of blocks in an actual subfamily. -/
theorem auxiliaryLiftFirstNormalizeSubfamily_card
    (J : Finset (Finset (AuxiliaryLiftFirstBaseComponent X))) (hJ : J ⊆ Blocks) :
    (auxiliaryLiftFirstNormalizeSubfamily hS X J).card = J.card := by
  unfold auxiliaryLiftFirstNormalizeSubfamily
  rw [Finset.card_map, ← Finset.card_map (f := Function.Embedding.subtype (· ∈ Blocks)),
    Finset.subtype_map_of_mem hJ]

/-- Subfamily normalization is injective on actual block subfamilies. -/
theorem auxiliaryLiftFirstNormalizeSubfamily_injOn :
    Set.InjOn (auxiliaryLiftFirstNormalizeSubfamily hS X) (↑(Blocks).powerset : Set _) := by
  intro A hA B hB he
  change A ∈ (Blocks).powerset at hA
  change B ∈ (Blocks).powerset at hB
  have hA' := Finset.mem_powerset.mp hA
  have hB' := Finset.mem_powerset.mp hB
  have hem := Finset.map_injective _ he
  rw [← Finset.subtype_map_of_mem hA', ← Finset.subtype_map_of_mem hB', hem]

/-- Taking all subfamilies before or after normalization gives the same finite collection. -/
theorem auxiliaryLiftFirstNormalizeSubfamily_powerset
    (J : Finset (Finset (AuxiliaryLiftFirstBaseComponent X))) :
    J.powerset.image (auxiliaryLiftFirstNormalizeSubfamily hS X) =
      (auxiliaryLiftFirstNormalizeSubfamily hS X J).powerset := by
  ext A
  rw [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨B, hB, rfl⟩ C hC
    obtain ⟨K, hK, he⟩ := (mem_auxiliaryLiftFirstNormalizeSubfamily hS X B C).mp hC
    exact (mem_auxiliaryLiftFirstNormalizeSubfamily hS X J C).mpr ⟨K, Finset.mem_powerset.mp hB hK, he⟩
  · intro hA
    let B := J.filter fun K => ∃ hK : K ∈ Blocks, auxiliaryLiftFirstIsolatedBlock X hS ⟨K, hK⟩ ∈ A
    refine ⟨B, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext C
    rw [mem_auxiliaryLiftFirstNormalizeSubfamily]
    constructor
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hK).2
      exact h
    · intro hC
      obtain ⟨K, hK, he⟩ := (mem_auxiliaryLiftFirstNormalizeSubfamily hS X J C).mp (hA hC)
      exact ⟨K, Finset.mem_filter.mpr ⟨hK, K.2, he.symm ▸ hC⟩, he⟩

/-- The full family normalizes to the extracted block collection. -/
theorem auxiliaryLiftFirstNormalizeSubfamily_all :
    auxiliaryLiftFirstNormalizeSubfamily hS X Blocks = auxiliaryLiftFirstNormalizedBlocks hS X := by
  ext B
  rw [mem_auxiliaryLiftFirstNormalizeSubfamily, mem_auxiliaryLiftFirstNormalizedBlocks_iff]
  exact ⟨fun ⟨K, _, he⟩ => ⟨K, he⟩, fun ⟨K, he⟩ => ⟨K, K.2, he⟩⟩

/-- A nonempty subfamily of the actual blocks is exactly a nonempty subfamily
of the corresponding normalized blocks. -/
def auxiliaryLiftFirstNormalizedSubfamilyEquiv :
    ↥((auxiliaryLiftFirstExpandedComponents X).powerset.erase ∅) ≃
      ↥((auxiliaryLiftFirstNormalizedBlocks hS X).powerset.erase ∅) :=
  Equiv.ofBijective (fun J => ⟨auxiliaryLiftFirstNormalizeSubfamily hS X J.val, by
    have hj := Finset.mem_erase.mp J.2
    have hj' : J.val ⊆ Blocks := Finset.mem_powerset.mp hj.2
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · have he := auxiliaryLiftFirstNormalizeSubfamily_card hS X J.val hj'
      intro hempty
      rw [hempty, Finset.card_empty] at he
      exact hj.1 (Finset.card_eq_zero.mp he.symm)
    · rw [← auxiliaryLiftFirstNormalizeSubfamily_all hS X, ← auxiliaryLiftFirstNormalizeSubfamily_powerset hS X Blocks]
      exact Finset.mem_image_of_mem _ hj.2⟩) (by
    constructor
    · intro A B he
      exact Subtype.ext ((auxiliaryLiftFirstNormalizeSubfamily_injOn hS X) (Finset.mem_erase.mp A.2).2
        (Finset.mem_erase.mp B.2).2 (congrArg Subtype.val he))
    · intro A
      have ha := Finset.mem_erase.mp A.2
      let Z := A.val
      have hm : Z ∈ (auxiliaryLiftFirstNormalizedBlocks hS X).powerset := ha.2
      rw [← auxiliaryLiftFirstNormalizeSubfamily_all hS X, ← auxiliaryLiftFirstNormalizeSubfamily_powerset hS X Blocks] at hm
      obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp hm
      have hne : J ≠ ∅ := by
        rintro rfl
        apply ha.1
        change Z = ∅
        rw [← he]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        obtain ⟨K, hK, _⟩ := (mem_auxiliaryLiftFirstNormalizeSubfamily hS X ∅ B).mp hB
        exact Finset.notMem_empty K.val hK
      exact ⟨⟨J, Finset.mem_erase.mpr ⟨hne, hJ⟩⟩, Subtype.ext he⟩)

end Subfamilies

section Marks

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "T" => U.sectorEquiv s
local notation "ref" => auxiliaryReference T
local notation "Face" => U.family.Plaquette (some s)

/-- A normalized block's change relative to the common reference contact set. -/
def auxiliaryLiftFirstNormalizedBlockChange (B : AuxiliaryLiftFirstNormalizedBlock T) : Finset Face :=
  interfacePerturbedContactFaces U s B.val.history.interface ∆ interfacePerturbedContactFaces U s ref

/-- The contact test reads the reference and the isolated block changes. -/
def auxiliaryLiftFirstNormalizedContact (x : U.family.Label (some s))
    (J : Finset (AuxiliaryLiftFirstNormalizedBlock T)) : ℤ :=
  if ∃ p ∈ (interfacePerturbedContactFaces U s ref ∆ J.biUnion (auxiliaryLiftFirstNormalizedBlockChange U s)),
    p ∈ U.family.carrier (some s) x then 1 else 0

/-- The normalized interaction activity depends only on the required blocks and the label. -/
def auxiliaryLiftFirstNormalizedInteractionWeight (t : ℝ) (J : Finset (AuxiliaryLiftFirstNormalizedBlock T))
    (x : U.family.Label (some s)) : ℝ :=
  contactActivity U.family t (some s) x *
    (interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U s x) J : ℝ)

local notation "S₀" => U.sectorEquiv s

/-- An interaction mark requires a nonempty set of isolated blocks each meeting its footprint. -/
def AuxiliaryLiftFirstNormalizedMarkDecoration : AuxiliaryNormalizedMarkLabel U s → Type
  | .inl _ => PUnit
  | .inr x => {J : Finset (AuxiliaryLiftFirstNormalizedBlock S₀) // J.Nonempty ∧
      ∀ B ∈ J, ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr x))}

/-- Actual normalized blocks and attached labels give a signed marked hard-core gas
on the matching's own contact plaquette carrier. -/
abbrev auxiliaryLiftFirstNormalizedGasData (t : ℝ) : GasData Face where
  Comp := AuxiliaryLiftFirstNormalizedBlock S₀
  Lab := AuxiliaryNormalizedMarkLabel U s
  Mk := AuxiliaryLiftFirstNormalizedMarkDecoration U s
  cf := auxiliaryLiftFirstNormalizedBlockFootprint U s
  lf := auxiliaryNormalizedMarkFootprint U s
  compat A B := Disjoint (auxiliaryLiftFirstExpandedFaces A.val) (auxiliaryLiftFirstExpandedFaces B.val)
  compat_of_disjoint := by
    intro A B h
    apply Finset.disjoint_left.mpr
    intro q hA hB
    unfold auxiliaryLiftFirstNormalizedBlockFootprint auxiliaryWindowContactFaces at h
    exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem _ hA) (Finset.mem_image_of_mem _ hB)
  cw B := Real.exp (-t * B.val.history.excess)
  mw x := match x with
    | .inl a => fun _ => auxiliaryReferenceMarkWeight U s t a
    | .inr x => fun J => auxiliaryLiftFirstNormalizedInteractionWeight U s t J.val x
  req x := match x with
    | .inl _ => fun _ => ∅
    | .inr _ => fun J => J.val
  req_overlap := by
    rintro (x | x) m B hB
    · exact (Finset.notMem_empty _ hB).elim
    · exact m.2.2 B hB

end Marks

end
end TiltedIsing.Impl.Interface
