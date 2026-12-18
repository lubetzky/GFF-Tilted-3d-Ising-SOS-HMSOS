-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedSubsets
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights

/-! # Tree and retained-subset budgets for the occupied C.3 shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Summing the compatible histories at a balanced choice costs the tree
assignment factor at the complement of its surviving slots. -/
theorem packet7C3OccupiedChoiceHistoryCount_le
    {n : ℕ} {f : Fin n → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) :
    let σ := jetKernelOneStepInputEnum f
    let role := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
    ∀ (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f)
      (firstTreeBalancedRoleEnum role h)
    (∑ T ∈ wickSpanningTrees (V := Fin n),
      (compatibleContractionHistories T.toList A.blackVertex A.whiteVertex).card) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees
        (fun i => f i - (packet7C3OccupiedSurvivingSubsets f S i).card)) := by
  intro σ role h A
  have hCount := jetKernelOneStep_wick_histories_sum_le_assigned A.blackVertex A.whiteVertex
  have hCapacity (i : Fin n) :
      Nat.card {j // Sum.elim A.blackVertex A.whiteVertex j = i} =
        f i - (packet7C3OccupiedSurvivingSubsets f S i).card :=
    packet7C3OccupiedSurvivingSubsets_capacity β S h i
  simp_rw [hCapacity] at hCount
  exact hCount

/-- The absolute mass at one output degree reindexes to the existing
retained-subset budget. The sign and the slow Fourier probes can be
kept in the individual rows before taking the bound. -/
theorem packet7C3OccupiedChoiceMass_sum_le
    {n : ℕ} {f : Fin n → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (t : ℕ) (Γ : ℝ) (η B : ℝ≥0∞)
    (weight : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f))) → ℝ≥0∞) :
    let σ := jetKernelOneStepInputEnum f
    let role S := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
    (∀ S, weight S ≤
      if h : firstTreeRoleCount (role S) .fastWhite = firstTreeRoleCount (role S) .fastBlack then
        if firstTreeRoleCount (role S) .external = t then
          let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f)
            (firstTreeBalancedRoleEnum (role S) h)
          B * ((∑ T ∈ wickSpanningTrees (V := Fin n),
            ((compatibleContractionHistories T.toList A.blackVertex A.whiteVertex).card : ℝ≥0∞)) *
            η^(n-1) * ENNReal.ofReal (Γ^(firstTreeRoleCount (role S) .fastBlack - (n-1))))
        else 0
      else 0) →
    (∑ S, weight S) ≤ B * referenceUV_torusRetainedSubsetBudget f t Γ η := by
  classical
  intro σ role hWeight
  let e := packet7C3OccupiedSurvivingSubsets f
  let count (R : ∀ i, Finset (Fin (f i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (R i).card)) : ℝ≥0∞) *
      η^(n-1) * ENNReal.ofReal (Γ^((∑ i, (f i - (R i).card))/2 - (n-1)))
  have hBound (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) :
      weight S ≤ if (∑ i, (e S i).card) = t then B * count (e S) else 0 := by
    refine (hWeight S).trans ?_
    split_ifs with h hu hr
    · let m := firstTreeRoleCount (role S) .fastBlack
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f)
        (firstTreeBalancedRoleEnum (role S) h)
      have hCap (i : Fin n) :
          Nat.card {j : Fin m ⊕ Fin m // Sum.elim A.blackVertex A.whiteVertex j = i} =
            f i - (e S i).card := packet7C3OccupiedSurvivingSubsets_capacity β S h i
      have hFast : (∑ i, (f i - (e S i).card))/2 = m := by
        simp_rw [← hCap]
        rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv
          (Sum.elim A.blackVertex A.whiteVertex))]
        simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
        omega
      have hCount : (∑ T ∈ wickSpanningTrees (V := Fin n),
          ((compatibleContractionHistories T.toList A.blackVertex A.whiteVertex).card : ℝ≥0∞)) ≤
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (e S i).card)) : ℝ≥0∞) := by
        rw [← Nat.cast_sum]
        exact_mod_cast packet7C3OccupiedChoiceHistoryCount_le β S h
      unfold count
      rw [hFast]
      exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hCount le_rfl) le_rfl)
    · exact (hr ((packet7C3OccupiedSurvivingSubsets_sum_card β S h).symm.trans hu)).elim
    all_goals exact zero_le
  calc
    _ ≤ ∑ S, if (∑ i, (e S i).card) = t then B * count (e S) else 0 :=
      Finset.sum_le_sum fun S _ => hBound S
    _ = B * referenceUV_torusRetainedSubsetBudget f t Γ η := by
      rw [Equiv.sum_comp e (fun R => if (∑ i, (R i).card) = t then B * count R else 0)]
      rw [← Finset.sum_filter, referenceUV_torusRetainedSubsetBudget, Finset.mul_sum]

/-- The degree reserve bounds the complete branching readout after
summing the choices at one output degree. -/
theorem packet7C3OccupiedChoiceMass_degree_le
    {n t : ℕ} (hn : 2 ≤ n) (f : Fin n → ℕ)
    (Γ η A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (B M : ℝ≥0∞)
    (hM : M ≤ B * referenceUV_torusRetainedSubsetBudget f t Γ (ENNReal.ofReal η)) :
    M ≤ B * ENNReal.ofReal (((n-2).factorial : ℝ) / 2^n * (η/Γ)^(n-1) * A^(∑ i, f i)) := by
  have h := referenceUV_torusRetainedSubsetBudget_sum_degree_le
    hn f {t} Γ η 1 A hΓ hη zero_le_one hA
  apply hM.trans
  apply mul_le_mul' le_rfl
  simpa only [Finset.sum_singleton, one_pow, ENNReal.ofReal_one, one_mul] using h

end TiltedIsing.Impl.Reference
