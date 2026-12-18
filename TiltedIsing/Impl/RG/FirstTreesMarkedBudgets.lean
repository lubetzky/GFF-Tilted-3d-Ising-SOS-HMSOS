-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkedSpatial
public import TiltedIsing.Impl.RG.FirstTreesRoleWeights
import Mathlib.Tactic

/-! # Keeping one external marking while summing field choices

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A marked pointwise profile is kept at the actual output
root. Only unmarked legs are replaced by their convolution norms.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Marking a leg does not lose its small external occurrence cost.
The pointwise profile multiplies that same cost before the remaining
external legs are independently summed. -/
theorem firstTreeMarkedSpatialLegs_le_budgets {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d)) (b : ℝ)
    (external profile : Fin t → ℝ)
    (he : ∀ i, 0 ≤ external i) (hp : ∀ i, 0 ≤ profile i)
    (hmark : ∀ i, ‖e i root‖*Real.exp (b*occurrenceEdgeCost (centre i) (output root)) ≤
      external i*profile i)
    (hleg : ∀ i, (∑ y, ‖e i y‖*Real.exp (b*occurrenceEdgeCost (centre i) (output y))) ≤
      external i) :
    firstTreeMarkedSpatialLegs e centre output root b ≤
      (∏ i, external i)*∑ i, profile i := by
  rw [firstTreeMarkedSpatialLegs,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hprod := Finset.prod_le_prod₀
    (s := Finset.univ.erase i)
    (fun j _ => Finset.sum_nonneg (fun y _ => by positivity))
    (fun j _ => hleg j)
  have h := mul_le_mul (hmark i) hprod
    (Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun y _ => by positivity)))
    (mul_nonneg (he i) (hp i))
  convert h using 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

/-- The external-slot enumeration is injective on the original carrier,
so marking retained slots never incurs a fictitious multiplicity. -/
theorem firstTreeRoleExternalSlot_injective {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) :
    Function.Injective (firstTreeRoleExternalSlot role h) := by
  intro i j hij
  have he := congrArg Fin.val ((firstTreeBalancedRoleEnum role h).injective hij)
  apply Fin.ext
  simpa only [Fin.val_natAdd,Nat.add_left_cancel_iff] using he

/-- Markings of one balanced choice are dominated by the original-slot
markings, retaining the actual pointwise root profile. -/
theorem firstTreeRole_marking_sum_le {N : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (profile : Fin N → ℝ) (hp : ∀ j, 0 ≤ profile j) :
    (∑ i, profile (firstTreeRoleExternalSlot role h i)) ≤ ∑ j, profile j := by
  calc
    _ = ∑ j ∈ Finset.univ.image (firstTreeRoleExternalSlot role h), profile j := by
      rw [Finset.sum_image (fun i _ j _ hij => firstTreeRoleExternalSlot_injective role h hij)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hp j)

/-- Every balanced choice keeps the same original-slot marked profile
and the exact original-slot padded product. -/
theorem firstTreeRole_marked_budget_bound {N d : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (e : Fin N → GeneratorSpace d) (centre : Fin N → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d)) (b : ℝ)
    (u v : Fin N → CorrectGramSpace) (external profile : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖*Real.exp (b*occurrenceEdgeCost (centre j) (output root)) ≤
      external j*profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖*Real.exp (b*occurrenceEdgeCost (centre j) (output y))) ≤
      external j) :
    (((∏ i, max 1 ‖u (firstTreeRoleBlackSlot role h i)‖) *
        ∏ j, max 1 ‖v (firstTreeRoleWhiteSlot role h j)‖) *
      firstTreeMarkedSpatialLegs (e ∘ firstTreeRoleExternalSlot role h)
        (centre ∘ firstTreeRoleExternalSlot role h) output root b) ≤
      (∏ j, firstTreeRoleSlotWeight role u v external j) * ∑ j, profile j := by
  let G := (∏ i, max 1 ‖u (firstTreeRoleBlackSlot role h i)‖) *
    ∏ j, max 1 ‖v (firstTreeRoleWhiteSlot role h j)‖
  have hG : 0 ≤ G := by dsimp [G]; positivity
  calc
    _ ≤ G*((∏ i, external (firstTreeRoleExternalSlot role h i)) *
        ∑ i, profile (firstTreeRoleExternalSlot role h i)) :=
      mul_le_mul_of_nonneg_left (firstTreeMarkedSpatialLegs_le_budgets _ _ _ _ _
        (external ∘ firstTreeRoleExternalSlot role h) (profile ∘ firstTreeRoleExternalSlot role h)
        (fun i => he _) (fun i => hp _) (fun i => hmark _) (fun i => hleg _)) hG
    _ = (∏ j, firstTreeRoleSlotWeight role u v external j) *
        ∑ i, profile (firstTreeRoleExternalSlot role h i) := by
      rw [firstTreeRoleSlotWeight_product role h]
      exact (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstTreeRole_marking_sum_le role h profile hp) (by
      apply Finset.prod_nonneg
      intro j hj
      unfold firstTreeRoleSlotWeight
      split <;> first | positivity | exact he j)

end TiltedIsing.Impl.RG
