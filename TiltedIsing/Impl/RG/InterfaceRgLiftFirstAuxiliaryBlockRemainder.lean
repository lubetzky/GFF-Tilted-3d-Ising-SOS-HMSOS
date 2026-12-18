-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowBudget
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjectionCount
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRestrictionExcess
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryExcess
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryOwnerMultiplicity

/-! # Block remainder after retaining the complete long rows -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "G" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

private theorem rawOrbitFaces_eq_retainedOwnerUnion :
    cylOrientedFace G '' auxiliaryLiftFirstRawFaces X =
      {q | ∃ d : AuxiliaryLiftFirstRawOwner X, q ∈ auxiliaryLiftFirstRetainedOwnerFaces X d} := by
  ext q
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hf
    rw [auxiliaryLiftFirst_baseFootprint_eq_originalOwners X B] at hB
    rcases hB with (ha | ha) | ha
    · obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp ha
      obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hd
      exact ⟨.inl (.inl d), ⟨f, hd, rfl⟩, f, hf.1, rfl⟩
    · obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp ha
      exact ⟨.inl (.inr d), ⟨f, hd.1, rfl⟩, f, hd.2, rfl⟩
    · obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp ha
      obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hd
      exact ⟨.inr d, ⟨f, hd, rfl⟩, f, hf.1, rfl⟩
  · rintro ⟨d, hd⟩
    rcases d with (d | d) | d
    · obtain ⟨f, hf, rfl⟩ := hd.1
      let z := cylLiftFirstInterfaceLowerBaseObject H F (.inl d)
      let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk z
      refine ⟨f, Set.mem_iUnion.mpr ⟨B, ?_⟩, rfl⟩
      rw [auxiliaryLiftFirst_baseFootprint_eq_originalOwners X B]
      exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨d,
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hf⟩))
    · have hf := hd
      change q ∈ (cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint H d) ∩
        (cylOrientedFace G '' orientedReferenceFaces ref) at hf
      rw [liftFirst_cylFace_image_inter_reference (auxiliaryReference_periodic S)] at hf
      obtain ⟨f, hf, rfl⟩ := hf
      let z := cylLiftFirstInterfaceLowerBaseObject H F (.inr d)
      let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk z
      refine ⟨f, Set.mem_iUnion.mpr ⟨B, ?_⟩, rfl⟩
      rw [auxiliaryLiftFirst_baseFootprint_eq_originalOwners X B]
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨d,
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hf⟩))
    · obtain ⟨f, hf, rfl⟩ := hd.1
      let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk (.inr d)
      refine ⟨f, Set.mem_iUnion.mpr ⟨B, ?_⟩, rfl⟩
      rw [auxiliaryLiftFirst_baseFootprint_eq_originalOwners X B]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨d,
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hf⟩)

private theorem sum_isolatedExcess_eq
    (hS : AuxiliarySectorVerticalActive S) :
    (∑ B : AuxiliaryLiftFirstBaseComponent X,
      (auxiliaryLiftFirstRestrictedHistory X (· = B) hS).history.excess) =
      X.history.excess := by
  simp_rw [auxiliaryLiftFirst_isolatedExcess_eq]
  rw [auxiliaryLiftFirst_blockExcess_eq_ownerSum]
  simp only [Finset.mem_univ, ite_true]
  rw [auxiliaryHistory_excess_eq_defectSums]
  conv_lhs => rw [Fintype.sum_sum_type]
  rfl

/-- The three projected stage differences add at most `3E` reference
tile orbits to the union of the assigned footprints of an actual history. -/
theorem auxiliaryLiftFirst_expandedRemainder_card_le
    (hS : AuxiliarySectorVerticalActive S) :
    ((((auxiliaryLiftFirstExpandedFaces X : Set _) \
      (cylOrientedFace G '' auxiliaryLiftFirstRawFaces X)).ncard : ℕ) : ℝ) ≤
        3 * X.history.excess := by
  let Q (B : AuxiliaryLiftFirstBaseComponent X) :=
    cylOrientedFace G '' (cylLiftFirstInterfaceBaseFootprintComponents H F B).1
  let extra (B : AuxiliaryLiftFirstBaseComponent X) :=
    (auxiliaryLiftFirstExpandedFootprint X B).filter (· ∉ Q B)
  have hsub : (auxiliaryLiftFirstExpandedFaces X : Set _) \
      (cylOrientedFace G '' auxiliaryLiftFirstRawFaces X) ⊆
      (Finset.univ.biUnion extra : Set _) := by
    rintro q ⟨hq, hn⟩
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hq
    have c : q ∉ Q B := fun ⟨f, hf, he⟩ => hn ⟨f, Set.mem_iUnion.mpr ⟨B, hf⟩, he⟩
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hB, c⟩⟩
  have hExtra (B : AuxiliaryLiftFirstBaseComponent X) :
      ((extra B).card : ℝ) ≤ 3 * (auxiliaryLiftFirstRestrictedHistory X (· = B) hS).history.excess := by
    have heq : (extra B : Set _) = (auxiliaryLiftFirstExpandedFootprint X B : Set _) \ Q B := by
      ext q
      exact Finset.mem_filter
    have hb := auxiliaryLiftFirst_isolatedClosureBound X hS B
    rwa [← heq, Set.ncard_coe_finset] at hb
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  calc
    _ ≤ ((Finset.univ.biUnion extra).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ B, ((extra B).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ B, 3 * (auxiliaryLiftFirstRestrictedHistory X (· = B) hS).history.excess :=
      Finset.sum_le_sum fun B _ => hExtra B
    _ = 3 * X.history.excess := by rw [← Finset.mul_sum, sum_isolatedExcess_eq X hS]

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Retain every complete original-owner slot of length at least L.
-- All other faces in the actual expanded window are paid by the slot
-- count and the three added projection sets. The right side uses the
-- exact excess of the underlying three-stage history.
theorem auxiliaryLiftFirst_expanded_shortRemainder (hS : AuxiliarySectorVerticalActive S) (L : ℕ) :
    let covered := {q | ∃ d j, L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard ∧
      q ∈ auxiliaryLiftFirstRetainedSlot X d j}
    ((((auxiliaryLiftFirstExpandedFaces X : Set _) \ covered).ncard : ℕ) : ℝ) ≤
        (38 * (L : ℝ) + 3) * X.history.excess := by
  intro covered
  let W : Set (CylOrientedFace G) := auxiliaryLiftFirstExpandedFaces X
  let raw := cylOrientedFace G '' auxiliaryLiftFirstRawFaces X
  have h₁ := auxiliaryLiftFirst_expandedRemainder_card_le X hS
  have h₂ : (((raw \ covered).ncard : ℕ) : ℝ) ≤ 38 * (L : ℝ) * X.history.excess := by
    unfold raw
    rw [rawOrbitFaces_eq_retainedOwnerUnion X]
    exact auxiliaryLiftFirst_retained_shortRemainder X L
  have hsub : W \ covered ⊆ (W \ raw) ∪ (raw \ covered) := by
    rintro q ⟨hq, hc⟩
    by_cases h : q ∈ raw
    · exact Or.inr ⟨h, hc⟩
    · exact Or.inl ⟨hq, h⟩
  have hfin : raw.Finite := by
    apply (Finset.finite_toSet (auxiliaryLiftFirstExpandedFaces X)).subset
    rintro q ⟨f, hf, rfl⟩
    obtain ⟨B, hf⟩ := Set.mem_iUnion.mp hf
    obtain ⟨d, _, hf⟩ := Set.mem_iUnion₂.mp hf
    exact auxiliaryLiftFirstBaseFace_mem_expandedFaces X d hf
  have hcard := (Set.ncard_le_ncard hsub ((Finset.finite_toSet _).sdiff.union hfin.sdiff)).trans
    (Set.ncard_union_le (W \ raw) (raw \ covered))
  have hcard' : (((W \ covered).ncard : ℕ) : ℝ) ≤
      ((W \ raw).ncard : ℝ) + ((raw \ covered).ncard : ℝ) := by exact_mod_cast hcard
  nlinarith only [hcard', h₁, h₂]

end
end TiltedIsing.Impl.RG
