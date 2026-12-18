-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthComponentSum

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget

/-! # Price the allocated birth activities before the arity sum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent (birthLocalSize)

/-- The component sum is bounded using the original predecessor
mass, the primitive local and ratio changes, and the ordinary
activity of the appropriate chronological side. -/
theorem birthChildComponentCap_sum_le_of_history
    {D : KernelChart} {r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b M Cs Cd a activity : ℝ) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (keep : List (Option ℕ) → Prop)
    (k i : Fin r) (l : ℕ) (ord pred : ENNReal) (hord : ord < ⊤) :
    let t := j + 1
    let s := infraredScale D.shell t
    let Z := if i < k then Y else X
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let ζ := 1 + (X.history t).2
    let ξ := 1 + (Z.history t).2
    let C := (Item5InputComponent.all.card : ℝ) * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
    ‖ζ‖ ≤ 2 → ‖ξ‖ ≤ 2 → birthLocalSize H K ≤ a →
    max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ 1 →
    (keep [some t] → max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ activity) →
    (l = 0 → Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ keep) κ b s s ≤ ord) →
    (∑ c ∈ Item5InputComponent.all,
      birthChildComponentCap X Y j F κ τ b (M * s) Cs Cd M keep k i c l pred) ≤
      if l = 0 then
        if i = k then
          (if keep [] then ENNReal.ofReal (C * a) else 0) + ENNReal.ofReal (18 * a) * ord
        else ord + (if keep [some t] then ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * activity) else 0)
      else
        if i = k then ENNReal.ofReal (18 * a) * pred +
          (if l = 1 ∧ keep [] then ENNReal.ofReal (inheritedSingletonConstant b Cd) else 0)
        else pred + (if l = 1 ∧ keep [] then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) := by
  intro t s Z H K ζ ξ C hζ hξ hchange hsmall hact hOrd
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hratio : ‖(Y.history t).2 - (X.history t).2‖ ≤ a := by
    change ‖KernelChart.z K - KernelChart.z H‖ ≤ a
    unfold birthLocalSize at hchange
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hchange
  have hprice (C : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
      ‖z‖ₑ * ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C))) ≤
        ENNReal.ofReal (inheritedSingletonConstant b C) := by
    have he : ‖z‖ₑ ≤ (2 : ENNReal) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hz
    refine (mul_le_mul_left he _).trans_eq ?_
    simp only [inheritedSingletonConstant,
      ENNReal.ofReal_mul (show 0 ≤ 2 * (Fintype.card (Fin 2 → JetLeg) : ℝ) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
      ENNReal.ofReal_mul (show 0 ≤ (3 : ℝ) by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    ac_rfl
  by_cases hl : l = 0
  · subst l
    rw [ite_eq_left rfl]
    by_cases hik : i = k
    · subst i
      rw [ite_eq_left rfl, birthChildComponentCap_sum_emptySelected]
      have hOrdX : Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s ≤ ord := by
        have hZ : Z = X := ite_eq_right (lt_irrefl k)
        simpa only [hZ] using hOrd rfl
      refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hratio (by norm_num))) hOrdX)
      by_cases hkeep : keep []
      · rw [ite_eq_left hkeep, ite_eq_left hkeep]
        let L := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
          2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
        let S := Item5CenteredState.selection D t []
        have hS : S ⊆ Item5InputComponent.all := by
          have hm : Item5InputComponent.regular ∈ Item5InputComponent.all := by simp [Item5InputComponent.all]
          unfold S Item5CenteredState.selection
          split
          · exact Finset.Subset.rfl
          · exact Finset.singleton_subset_iff.mpr hm
        have hcard : (S.card : ENNReal) ≤ (Item5InputComponent.all.card : ENNReal) :=
          Nat.cast_le.mpr (Finset.card_le_card hS)
        change (S.card : ENNReal) * ENNReal.ofReal (L * birthLocalSize H K) ≤
          ENNReal.ofReal (C * a)
        refine (mul_le_mul' hcard (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hchange (by unfold L; positivity)))).trans_eq ?_
        unfold C
        change _ = ENNReal.ofReal ((Item5InputComponent.all.card : ℝ) * L * a)
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      · rw [ite_eq_right hkeep, ite_eq_right hkeep, mul_zero]
    · rw [ite_eq_right hik]
      have hG : Item5OrdinaryRow.mass (Z.inheritedOrdinaryRegularRows Z t F τ keep k i) κ b s s ≤ ord := by
        have he : Z.inheritedOrdinaryRegularRows Z t F τ keep k i = emptyBirthPredecessorRows Z t F τ keep := by
          funext u
          simp only [Item5PrimitivePrefix.inheritedOrdinaryRegularRows, emptyBirthPredecessorRows,
            hik, ite_false, ite_self]
        rw [he]
        exact hOrd rfl
      have hTaylor (hD : D.loc = .taylor) :
          Item5OrdinaryRow.mass (fun v => Z.inheritedTaylorChild Z t F τ keep k i
            (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
        rw [Z.inheritedTaylorChild_mass Z t F κ b τ keep k i]
        refine ENNReal.add_lt_top.mpr ⟨hG.trans_lt hord, ?_⟩
        split
        · let G : Hist t := fun u => (if i < k then Z else Z).history u.val
          have hGζ : ‖1 + KernelChart.z G‖ ≤ 2 := by
            change ‖1 + ((if i < k then Z else Z).history t).2‖ ≤ 2
            rw [ite_self]
            exact hξ
          exact (D.item5TaylorOldLocal_joined_le hD G κ b hGζ).trans_lt ENNReal.ofReal_lt_top
        · exact ENNReal.zero_lt_top
      rw [birthChildComponentCap_sum_emptySibling X Y j F κ τ b (M * s) Cs Cd M hb' keep k i hik pred
        (hG.trans_lt hord) hTaylor]
      have h := inheritedEmptyChildBudget_le_of_history Z Z j F κ τ b M hb hM rfl keep k i
        activity hξ hsmall (fun h => hact h.2) ord hG
      have hkeep : (i ≠ k ∧ keep [some (j + 1)]) ↔ keep [some (j + 1)] := and_iff_right hik
      simpa only [hkeep] using h
  · rw [ite_eq_right hl, birthChildComponentCap_sum_positive X Y j F κ τ b (M * s) Cs Cd M keep k i
      (Nat.pos_of_ne_zero hl) pred]
    have hr : ‖(1 + (Y.history t).2) - ζ‖ ≤ a := by
      unfold ζ
      rw [add_sub_add_left_eq_sub]
      exact hratio
    by_cases hik : i = k
    · rw [ite_eq_left hik, ite_eq_left hik]
      have hratio' : ENNReal.ofReal (18 * ‖(1 + (Y.history t).2) - ζ‖) ≤ ENNReal.ofReal (18 * a) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr (by norm_num))
      apply add_le_add (mul_le_mul_left hratio' pred)
      by_cases hg : l = 1 ∧ keep []
      · rw [ite_eq_left hg, ite_eq_left hg]
        exact hprice Cd hζ
      · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]
    · rw [ite_eq_right hik, ite_eq_right hik]
      apply add_le_add le_rfl
      by_cases hg : l = 1 ∧ keep []
      · rw [ite_eq_left hg, ite_eq_left hg]
        exact hprice Cs hξ
      · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
