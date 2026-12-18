-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBlockWeights
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryChangeCard
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryContactCount

/-! # The localized Möbius count for revised block subfamilies (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]) -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "Block" => AuxiliaryLiftFirstNormalizedBlock S
local notation "Face" => U.family.Plaquette (some s)

/-- The blocks whose changed plaquettes meet an individual label carrier. -/
def auxiliaryLiftFirstContactingBlocks (F : Finset Block) (x : U.family.Label (some s)) :
    Finset Block :=
  F.filter fun B => ∃ p ∈ U.family.carrier (some s) x,
    p ∈ auxiliaryLiftFirstNormalizedBlockChange U s B

/-- Distinct compatible blocks have disjoint changed plaquettes on the
unoriented contact carrier. -/
theorem auxiliaryLiftFirstCompatibleBlocks_changes_disjoint (hS : AuxiliarySectorVerticalActive S)
    (F : AuxiliaryLiftFirstCompatibleBlocks S) :
    (F.val : Set Block).Pairwise fun A B =>
      Disjoint (auxiliaryLiftFirstNormalizedBlockChange U s A)
        (auxiliaryLiftFirstNormalizedBlockChange U s B) := by
  intro A hA B hB hn
  apply Finset.disjoint_left.mpr
  intro p hpA hpB
  exact (auxiliaryLiftFirstUnion_contactChange U s A.val B.val (F.2 hA hB hn) hS p).2 ⟨hpA, hpB⟩

private theorem contactingBlocks_card_le_mass (hS : AuxiliarySectorVerticalActive S)
    (F : AuxiliaryLiftFirstCompatibleBlocks S) (x : U.family.Label (some s)) :
    (auxiliaryLiftFirstContactingBlocks U s F.val x).card ≤ C₀ * U.family.mass (some s) x := by
  let C := U.family.carrier (some s) x
  let changeInCarrier (B : Block) := C ∩ auxiliaryLiftFirstNormalizedBlockChange U s B
  haveI : Nonempty Face := by
    obtain ⟨p, _⟩ := U.family.carrier_nonempty (some s) x
    exact ⟨p⟩
  refine (interfacePerturbedContactingComponents_card_le_contactCarrier
    (auxiliaryLiftFirstContactingBlocks U s F.val x) changeInCarrier C ?_ ?_).trans
      (U.family.carrier_size_le _ x)
  · intro A hA B hB hn
    exact (auxiliaryLiftFirstCompatibleBlocks_changes_disjoint U s hS F
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hn).mono
      Finset.inter_subset_right Finset.inter_subset_right
  · intro B hB
    obtain ⟨p, hp, hpc⟩ := (Finset.mem_filter.mp hB).2
    exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hp, hpc⟩, hp⟩⟩

private theorem contact_insert_of_no_change (x : U.family.Label (some s)) (B : Block)
    (J : Finset Block)
    (hB : ∀ p ∈ U.family.carrier (some s) x, p ∉ auxiliaryLiftFirstNormalizedBlockChange U s B) :
    auxiliaryLiftFirstNormalizedContact U s x (insert B J) =
      auxiliaryLiftFirstNormalizedContact U s x J := by
  unfold auxiliaryLiftFirstNormalizedContact
  congr 1
  rw [Finset.biUnion_insert]
  apply propext
  constructor <;> rintro ⟨p, hp, hx⟩ <;> refine ⟨p, ?_, hx⟩
  · simpa only [Finset.mem_symmDiff, Finset.mem_union, hB p hx, false_or] using hp
  · simpa only [Finset.mem_symmDiff, Finset.mem_union, hB p hx, false_or] using hp

/-- The absolute nonempty Möbius coefficients of a label have sum at most
three to the power of its carrier size. The sum vanishes if its carrier
sees no changed plaquette. -/
theorem auxiliaryLiftFirstBlockMobius_absSum_le (hS : AuxiliarySectorVerticalActive S)
    (X : AuxiliaryInterfaceHistory S) (x : U.family.Label (some s)) :
    let F := auxiliaryLiftFirstNormalizedBlocks hS X
    (∑ J ∈ F.powerset.erase ∅,
      Int.natAbs (interfacePerturbedMobiusCoefficient (auxiliaryLiftFirstNormalizedContact U s x) J)) ≤
      if ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x
      then 3 ^ (C₀ * U.family.mass (some s) x) else 0 := by
  intro F
  let R := auxiliaryLiftFirstContactingBlocks U s F x
  let M := auxiliaryLiftFirstNormalizedContact U s x
  have hsum := interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside
    R F M (Finset.filter_subset _ _)
    (fun J => by unfold M auxiliaryLiftFirstNormalizedContact; split_ifs <;> simp)
    (fun B hBF hBR J _ => contact_insert_of_no_change U s x B J
      (fun p hp hc => hBR (Finset.mem_filter.mpr ⟨hBF, p, hp, hc⟩)))
  have hunion : auxiliaryHistoryContactChange U s X =
      F.biUnion (auxiliaryLiftFirstNormalizedBlockChange U s) := by
    rw [auxiliaryHistoryContactChange, (auxiliaryLiftFirstNormalizedBlocks_weightData U s hS X).2]
    rw [symmDiff_comm (interfacePerturbedContactFaces U s _) _, symmDiff_assoc,
      symmDiff_self, symmDiff_bot]
  have hR : R.Nonempty ↔
      ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x := by
    rw [hunion]
    constructor
    · rintro ⟨B, hB⟩
      obtain ⟨hBF, p, hpX, hp⟩ := Finset.mem_filter.mp hB
      exact ⟨p, Finset.mem_biUnion.mpr ⟨B, hBF, hp⟩, hpX⟩
    · rintro ⟨p, hp, hpX⟩
      obtain ⟨B, hBF, hpB⟩ := Finset.mem_biUnion.mp hp
      exact ⟨B, Finset.mem_filter.mpr ⟨hBF, p, hpX, hpB⟩⟩
  by_cases hre : R.Nonempty
  · rw [if_pos (hR.mp hre)]
    have hc := contactingBlocks_card_le_mass U s hS
      ⟨F, auxiliaryLiftFirstNormalizedBlocks_pairwise hS X⟩ x
    exact hsum.trans ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hc))
  · rw [if_neg (fun h => hre (hR.mpr h))]
    rw [Finset.not_nonempty_iff_eq_empty.mp hre] at hsum
    simpa using hsum

end
end TiltedIsing.Impl.Interface
