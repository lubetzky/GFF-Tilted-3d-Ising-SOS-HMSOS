-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
import TiltedIsing.Impl.RG.ReferenceUVTorusShellSingleVariation
import Mathlib.Tactic

/-! # The contracted-pair count for a single incoming block -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem oneBlock_history_count_le {m : ℕ}
    (black white : Fin m → Fin 1) (c : ℝ≥0∞) :
    (∑ S ∈ wickSpanningTrees (V := Fin 1),
      ∑ _ ∈ compatibleContractionHistories S.toList black white, c) ≤ c := by
  classical
  calc
    _ ≤ ∑ S ∈ ({∅} : Finset (Finset (ForestPair (Fin 1)))),
        ∑ _ ∈ compatibleContractionHistories S.toList black white, c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        have h := wickSpanningTrees_card hS
        have h0 : S.card = 0 := by simpa using h
        exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp h0)
      · intro S _ _
        exact zero_le
    _ ≤ c := by
      rw [Finset.sum_singleton,
        show (∅ : Finset (ForestPair (Fin 1))).toList = [] from Finset.toList_eq_nil.mpr rfl]
      let A := compatibleContractionHistories ([] : List (ForestPair (Fin 1))) black white
      change (∑ _ ∈ A, c) ≤ c
      let : Subsingleton (ContractionHistory m 0) := inferInstanceAs (Subsingleton Unit)
      have hA : A ⊆ ({Unit.unit} : Finset (ContractionHistory m 0)) :=
        fun x _ => Finset.mem_singleton.mpr (Subsingleton.elim x Unit.unit)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => zero_le).trans_eq
        (Finset.sum_singleton _ _)

/-- An active one-block placement contracts at least one pair, and
its only history has an empty spanning tree. Each omitted field
therefore costs exactly a square root of the Gram majorant. -/
theorem referencePlanar_p115_singlePlacementHistoryBudget_le
    {t : ℕ} (F : Fin 1 → ℕ) (Γ : ℝ) (hΓ : 0 ≤ Γ) (η W : ℝ≥0∞)
    (α : Fin t → Bool × Bool)
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin t))
    (hactive : ¬ ∀ i j, (κ i j).isSome) :
    referenceUV_torusPlacementHistoryBudget F Γ η W α β κ ≤
      W * (if 2 ≤ F 0-t then ENNReal.ofReal ((Real.sqrt Γ)^(F 0-t)) else 0) := by
  classical
  unfold referenceUV_torusPlacementHistoryBudget
  by_cases hk : referenceUV_hasUniquePlacementLabels κ
  swap
  · simp only [dite_eq_right hk, zero_le]
  rw [dite_eq_left hk]
  by_cases ha : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
      (referenceUV_placedSlotEquiv κ hk l).2.val
  swap
  · simp only [ite_eq_right ha, zero_le]
  simp only [ite_eq_left ha]
  let role := referenceUV_torusPlacedRole β κ
  let m := firstTreeRoleCount role .fastBlack
  by_cases hc : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  swap
  · simp only [role, dite_eq_right hc, zero_le]
  rw [dite_eq_left hc]
  let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F) (firstTreeBalancedRoleEnum role hc)
  have hslots : (referenceUV_placedSlots κ 0).card = t := by
    simpa only [Fin.sum_univ_one] using referenceUV_placedSlots_sum_card κ hk
  have hcapacity := referenceUV_torusPlaced_sum_capacity β κ hc
  rw [Fin.sum_univ_one, hslots] at hcapacity
  have hproper : t < F 0 := by
    push Not at hactive
    obtain ⟨i, j, hj⟩ := hactive
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hne : referenceUV_placedSlots κ 0 ≠ Finset.univ := by
      intro he
      have hj' : j ∈ referenceUV_placedSlots κ 0 := he.symm ▸ Finset.mem_univ j
      exact hj (Finset.mem_filter.mp hj').2
    simpa only [hslots, Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
  have htwo : 2 ≤ F 0-t := by omega
  simp only [ite_eq_left htwo, Nat.sub_self, pow_zero, mul_one, Nat.sub_zero]
  have hp : (Real.sqrt Γ)^(F 0-t) = Γ^m := by
    rw [hcapacity, pow_mul, Real.sq_sqrt hΓ]
  rw [hp]
  exact oneBlock_history_count_le A.blackVertex A.whiteVertex _

open scoped Classical in
/-- Summing active one-block placements leaves the exterior factorial,
the choice of retained set and the cost of the contracted pairs. -/
theorem referencePlanar_p115_singlePlacementBudget_sum_colors
    {t : ℕ} (F : Fin 1 → ℕ) (Γ : ℝ) (hΓ : 0 ≤ Γ) (η : ℝ≥0∞)
    (W : (∀ i, Fin (F i) → Bool × Bool) → ℝ≥0∞) :
    (∑ α : Fin t → Bool × Bool, ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin t),
        if ¬ ∀ i j, (κ i j).isSome then referenceUV_torusPlacementHistoryBudget F Γ η (W β) α β κ else 0) ≤
      (t.factorial : ℝ≥0∞) * (∑ β, W β) *
        ((F 0).choose t * (if 2 ≤ F 0-t then ENNReal.ofReal ((Real.sqrt Γ)^(F 0-t)) else 0)) := by
  classical
  let P := ∀ i, Fin (F i) → Option (Fin t)
  let E := ∀ i, Fin (F i) → Bool × Bool
  let X := if 2 ≤ F 0-t then ENNReal.ofReal ((Real.sqrt Γ)^(F 0-t)) else 0
  let U (α : Fin t → Bool × Bool) (β : E) (κ : P) :=
    if ¬ ∀ i j, (κ i j).isSome then referenceUV_torusPlacementHistoryBudget F Γ η (W β) α β κ else 0
  let V (α : Fin t → Bool × Bool) (β : E) (κ : P) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ l, α l = β (e l).1 (e l).2.val then W β * X else 0
    else 0
  have hpoint (α : Fin t → Bool × Bool) (β : E) (κ : P) : U α β κ ≤ V α β κ := by
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    swap
    · simp only [U, V, referenceUV_torusPlacementHistoryBudget, dite_eq_right hk, ite_self]
      exact le_rfl
    simp only [V, dite_eq_left hk]
    by_cases ha : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
        (referenceUV_placedSlotEquiv κ hk l).2.val
    swap
    · simp only [U, referenceUV_torusPlacementHistoryBudget, dite_eq_left hk, ite_eq_right ha, ite_self]
      exact le_rfl
    rw [ite_eq_left ha]
    by_cases hactive : ¬ ∀ i j, (κ i j).isSome
    · simp only [U, ite_eq_left hactive]
      exact referencePlanar_p115_singlePlacementHistoryBudget_le F Γ hΓ η (W β) α β κ hactive
    · simp only [U, ite_eq_right hactive]
      exact zero_le
  change (∑ α, ∑ β : E, ∑ κ : P, U α β κ) ≤ (t.factorial : ℝ≥0∞) * (∑ β, W β) * ((F 0).choose t * X)
  refine (Finset.sum_le_sum (fun α _ => Finset.sum_le_sum
    (fun β _ => Finset.sum_le_sum fun κ _ => hpoint α β κ))).trans_eq ?_
  rw [Finset.sum_comm]
  have hcolors (β : E) : (∑ α, ∑ κ, V α β κ) =
      (t.factorial : ℝ≥0∞) * ((F 0).choose t * (W β * X)) := by
    rw [Finset.sum_comm]
    have H := referenceUV_torusSinglePlacement_sum_colors (t := t) β (fun _ => W β * X)
    simpa only [V, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin] using H
  have hfactor (β : E) : (t.factorial : ℝ≥0∞) * ((F 0).choose t * (W β * X)) =
      ((t.factorial : ℝ≥0∞) * ((F 0).choose t * X)) * W β := by ac_rfl
  simp_rw [hcolors, hfactor, ← Finset.mul_sum]
  ac_rfl

open scoped Classical in
/-- The single-block color count with a named block cardinal. -/
theorem referencePlanar_p115_singlePlacementBudget_sum_colors_of_card_eq_one
    {t b : ℕ} (hb : b = 1) (F : Fin b → ℕ) (root : Fin b)
    (Γ : ℝ) (hΓ : 0 ≤ Γ) (η : ℝ≥0∞)
    (W : (∀ i, Fin (F i) → Bool × Bool) → ℝ≥0∞) :
    (∑ α : Fin t → Bool × Bool, ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin t),
        if ¬ ∀ i j, (κ i j).isSome then referenceUV_torusPlacementHistoryBudget F Γ η (W β) α β κ else 0) ≤
      (t.factorial : ℝ≥0∞) * (∑ β, W β) *
        ((F root).choose t * (if 2 ≤ F root-t then ENNReal.ofReal ((Real.sqrt Γ)^(F root-t)) else 0)) := by
  subst b
  have hroot : root = 0 := Subsingleton.elim _ _
  rw [hroot]
  exact referencePlanar_p115_singlePlacementBudget_sum_colors F Γ hΓ η W

end TiltedIsing.Impl.RG
