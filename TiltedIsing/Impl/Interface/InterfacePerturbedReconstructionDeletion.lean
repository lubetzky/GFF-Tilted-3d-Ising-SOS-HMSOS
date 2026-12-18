-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionWeights

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-! # Deletion in a positive weighted history law -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped ENNReal symmDiff

/-- The face-count calculation after the geometric paste and the
disjointness of the two change sets have been established. -/
theorem interfacePerturbedDeletion_difference_of_disjoint_changes
    {P : Type*} [DecidableEq P] (reference remaining isolated combined pattern : Finset P)
    (E : ℝ)
    (hpaste : combined = reference ∆ ((remaining ∆ reference) ∪ (isolated ∆ reference)))
    (hdisjoint : Disjoint (remaining ∆ reference) (isolated ∆ reference))
    (hremoved : reference \ isolated ⊆ pattern)
    (harea : (isolated.card : ℝ) - reference.card = E) :
    combined ∆ remaining = isolated ∆ reference ∧
      ((isolated ∆ reference).card : ℝ) ≤ 2 * pattern.card + E := by
  constructor
  · ext p
    have hsep : ¬ (p ∈ remaining ∆ reference ∧ p ∈ isolated ∆ reference) :=
      fun h => Finset.disjoint_left.mp hdisjoint h.1 h.2
    rw [hpaste]
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hsep ⊢
    tauto
  · have hdiff : Disjoint (isolated \ reference) (reference \ isolated) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdiff, Nat.cast_add]
    have h₁ : (↑(isolated \ reference).card : ℝ) + (↑(isolated ∩ reference).card : ℝ) =
        isolated.card := by exact_mod_cast Finset.card_sdiff_add_card_inter isolated reference
    have h₂ : (↑(reference \ isolated).card : ℝ) + (↑(isolated ∩ reference).card : ℝ) =
        reference.card := by
      rw [Finset.inter_comm]
      exact_mod_cast Finset.card_sdiff_add_card_inter reference isolated
    have hp : (↑(reference \ isolated).card : ℝ) ≤ pattern.card := by
      exact_mod_cast Finset.card_le_card hremoved
    linarith only [h₁, h₂, hp, harea]

/-- Injective deletion gives the specified-group probability bound.
The weights can be coupled through the contact potential. The same proof applies to a
specified collection using its simultaneous-deletion ratio (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedSpecifiedGroups_le_of_deletionRatio
    {G : Type*} [DecidableEq G] (compatible : Finset G → Prop)
    (J : Finset G) (weight : Finset G → ℝ≥0∞) (bound : ℝ≥0∞)
    (hdelete : ∀ X, compatible X → J ⊆ X → compatible (X \ J))
    (hratio : ∀ X, compatible X → J ⊆ X → weight X ≤ bound * weight (X \ J))
    (hZ₀ : (∑' X : {X // compatible X}, weight X.1) ≠ 0)
    (hZtop : (∑' X : {X // compatible X}, weight X.1) ≠ ∞) :
    (∑' X : {X // compatible X ∧ J ⊆ X}, weight X.1) /
        (∑' X : {X // compatible X}, weight X.1) ≤ bound := by
  let Z := ∑' X : {X // compatible X}, weight X.1
  let delete (X : {X // compatible X ∧ J ⊆ X}) : {X // compatible X} :=
    ⟨X.1 \ J, hdelete X.1 X.2.1 X.2.2⟩
  have hinj : Function.Injective delete := by
    intro X Y hXY
    have hv : X.1 \ J = Y.1 \ J := congrArg Subtype.val hXY
    apply Subtype.ext
    simpa only [Finset.sdiff_union_of_subset X.2.2, Finset.sdiff_union_of_subset Y.2.2]
      using congrArg (fun S => S ∪ J) hv
  have hmass : (∑' X : {X // compatible X ∧ J ⊆ X}, weight X.1) ≤ bound * Z := calc
    _ ≤ ∑' X : {X // compatible X ∧ J ⊆ X}, bound * weight (delete X).1 :=
      ENNReal.tsum_le_tsum fun X => hratio X.1 X.2.1 X.2.2
    _ = bound * (∑' X : {X // compatible X ∧ J ⊆ X}, weight (delete X).1) :=
      ENNReal.tsum_mul_left
    _ ≤ bound * Z := mul_le_mul_right
      (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun X => weight X.1)) bound
  exact (ENNReal.div_le_div_right hmass Z).trans_eq (ENNReal.mul_div_cancel_right hZ₀ hZtop)

end TiltedIsing.Impl.Interface
