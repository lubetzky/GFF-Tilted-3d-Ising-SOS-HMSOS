-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementCount
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import Mathlib.Tactic

/-! # From the assembled block budget to retained subsets -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The analytic factor of an incoming tuple counts only retained subsets.
Its graph count uses the actual complement size of each block. -/
@[expose] noncomputable def referenceUV_torusRetainedSubsetBudget
    {b : ℕ} (F : Fin b → ℕ) (t : ℕ) (Γ : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset (∀ i, Finset (Fin (F i)))).filter
      (fun s => (∑ i, (s i).card) = t),
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
        η^(b-1) * ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1)))

/-- Exterior label counting with a general nonnegative incoming mass.
It is independent of whether a block is differenced. -/
theorem referenceUV_torusPlacementHistoryBudget_sum_colors
    {b t : ℕ} (F : Fin b → ℕ) (G : ℝ) (η : ℝ≥0∞)
    (W : (∀ i, Fin (F i) → Bool × Bool) → ℝ≥0∞) :
    (∑ α : Fin t → Bool × Bool, ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin t),
        referenceUV_torusPlacementHistoryBudget F G η (W β) α β κ) ≤
      (t.factorial : ℝ≥0∞) * (∑ β, W β) * referenceUV_torusRetainedSubsetBudget F t G η := by
  classical
  let E := ∀ i, Fin (F i) → Bool × Bool
  let P := ∀ i, Fin (F i) → Option (Fin t)
  let D (s : ∀ i, Finset (Fin (F i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
      η^(b-1) * ENNReal.ofReal (G^((∑ i, (F i - (s i).card))/2 - (b-1)))
  let Z (β : E) (κ : P) : ℝ≥0∞ :=
    let role := referenceUV_torusPlacedRole β κ
    if hc : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F)
        (firstTreeBalancedRoleEnum role hc)
      ∑ T ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories T.toList A.blackVertex A.whiteVertex,
        W β * η^(b-1) * ENNReal.ofReal (G^(firstTreeRoleCount role .fastBlack - (b-1)))
    else 0
  let V (α : Fin t → Bool × Bool) (β : E) (κ : P) : ℝ≥0∞ :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ l, α l = β (e l).1 (e l).2.val then Z β κ else 0
    else 0
  have hz (β : E) (κ : P) : Z β κ ≤ W β * D (referenceUV_placedSlots κ) := by
    unfold Z
    dsimp only
    split_ifs with hc
    swap
    · exact zero_le
    let role := referenceUV_torusPlacedRole β κ
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F) (firstTreeBalancedRoleEnum role hc)
    let p := η^(b-1) * ENNReal.ofReal (G^(firstTreeRoleCount role .fastBlack - (b-1)))
    have hcap (i : Fin b) : Nat.card {j // Sum.elim A.blackVertex A.whiteVertex j = i} =
        F i - (referenceUV_placedSlots κ i).card := referenceUV_torusPlaced_capacity β κ hc i
    have hm : (∑ i, (F i - (referenceUV_placedSlots κ i).card))/2 =
        firstTreeRoleCount role .fastBlack := by
      unfold role
      rw [referenceUV_torusPlaced_sum_capacity β κ hc]
      omega
    have ht := jetKernelOneStep_wick_histories_sum_le_assigned A.blackVertex A.whiteVertex
    simp_rw [hcap] at ht
    change (∑ T ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories T.toList
      A.blackVertex A.whiteVertex, W β * η^(b-1) *
        ENNReal.ofReal (G^(firstTreeRoleCount role .fastBlack - (b-1)))) ≤ _
    unfold D
    rw [hm]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    change (∑ T ∈ wickSpanningTrees, (↑(compatibleContractionHistories T.toList
      A.blackVertex A.whiteVertex).card : ℝ≥0∞) * (W β * p)) ≤ _
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    have hb : ((∑ T ∈ wickSpanningTrees,
        (compatibleContractionHistories T.toList A.blackVertex A.whiteVertex).card : ℕ) :
        ℝ≥0∞) ≤ (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => F i - (referenceUV_placedSlots κ i).card)) : ℝ≥0∞) := by
      exact_mod_cast ht
    calc
      _ ≤ (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => F i - (referenceUV_placedSlots κ i).card)) : ℝ≥0∞) * (W β * p) :=
        mul_le_mul' hb le_rfl
      _ = _ := by dsimp [p]; ac_rfl
  have hα (β : E) (κ : P) : (∑ α : Fin t → Bool × Bool, V α β κ) ≤
      if referenceUV_hasUniquePlacementLabels κ then W β * D (referenceUV_placedSlots κ) else 0 := by
    unfold V
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dif_pos hk, if_pos hk]
      let e := referenceUV_placedSlotEquiv κ hk
      let α₀ : Fin t → Bool × Bool := fun l => β (e l).1 (e l).2.val
      have he (α : Fin t → Bool × Bool) :
          (∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
            (referenceUV_placedSlotEquiv κ hk l).2.val) ↔ α = α₀ :=
        ⟨funext, fun h l => congrFun h l⟩
      simp_rw [he]
      simpa using hz β κ
    · simp [hk]
  have ht (β : E) :
      (∑ κ : P, if referenceUV_hasUniquePlacementLabels κ then W β * D (referenceUV_placedSlots κ)
        else 0) =
        (t.factorial : ℝ≥0∞) * (W β * referenceUV_torusRetainedSubsetBudget F t G η) := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter
      (p := referenceUV_hasUniquePlacementLabels) (fun κ => W β * D (referenceUV_placedSlots κ)),
      Finset.subtype_univ]
    have hf := referenceUV_sum_placements_eq_factorial (r := b) (t := t) (f := F)
      (fun s => W β * D s)
    unfold referenceUV_torusRetainedSubsetBudget
    simpa only [← Finset.mul_sum, D, ENNReal.ofReal_natCast] using hf
  change (∑ α, ∑ β : E, ∑ κ : P, V α β κ) ≤ _
  rw [Finset.sum_comm]
  simp_rw [show ∀ β : E, (∑ α : Fin t → Bool × Bool, ∑ κ : P, V α β κ) =
      ∑ κ : P, ∑ α : Fin t → Bool × Bool, V α β κ from fun _ => Finset.sum_comm]
  calc
    _ ≤ ∑ β : E, (t.factorial : ℝ≥0∞) * (W β * referenceUV_torusRetainedSubsetBudget F t G η) :=
      Finset.sum_le_sum fun β _ =>
        (Finset.sum_le_sum (fun κ _ => hα β κ)).trans_eq (ht β)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Summing the output colors pays exactly one color assignment for
each placement. The outgoing exterior factorial cancels against the
number of labelings of a fixed retained occurrence set. -/
theorem referenceUV_torusOrderedBlockBudget_sum_colors_le_of_occupied
    {r q d b : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (R Q F : Fin b → ℕ) (hocc : ∀ i, 0 < F i + Q i ∧ Even (F i))
    (χ' : ∀ i, Fin (Q i) → Bool) (u : Finset (Fin (2*d)))
    (δ : ℝ) (η : ℝ≥0∞) :
    let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let K (β : ∀ i, Fin (F i) → Bool × Bool) i :=
      referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h n (j i)
    (∑ α : Fin u.card → Bool × Bool,
      referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F χ' u α δ η) ≤
      ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) *
        (∑ β : ∀ i, Fin (F i) → Bool × Bool,
          ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K β i).variation) *
          referenceUV_torusRetainedSubsetBudget F u.card (1000 * (2 : ℝ)^h) η := by
  classical
  intro j K
  let E := ∀ i, Fin (F i) → Bool × Bool
  let W (β : E) := ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K β i).variation
  let G := 1000 * (2 : ℝ)^h
  let c := (∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ))
  let a := (u.card.factorial : ℝ)
  have hform (α : Fin u.card → Bool × Bool) :
      referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F χ' u α δ η =
        ENNReal.ofReal (c/a) * ∑ β : E, ∑ κ : (∀ i, Fin (F i) → Option (Fin u.card)),
          referenceUV_torusPlacementHistoryBudget F G η (W β) α β κ := by
    unfold referenceUV_torusOrderedBlockBudget
    simp only [dite_eq_left hocc]
    unfold c a
    rw [div_div] <;> rfl
  simp_rw [hform]
  rw [← Finset.mul_sum]
  refine (mul_le_mul' le_rfl (referenceUV_torusPlacementHistoryBudget_sum_colors F G η W)).trans_eq ?_
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have ha' : ENNReal.ofReal a = (u.card.factorial : ℝ≥0∞) := ENNReal.ofReal_natCast _
  simp only [← mul_assoc]
  rw [← ha',
    ← ENNReal.ofReal_mul (div_nonneg hc ha.le), div_mul_cancel₀ c ha.ne']

set_option backward.isDefEq.respectTransparency false in
/-- Summing outgoing colors leaves the same retained-subset count
for a difference of cutoff families. The mass sum keeps the marked
input measured after subtracting the two kernels. -/
theorem referenceUV_torusOrderedBlockDifferenceBudget_sum_colors
    {r q d b : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n n' : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (R Q F : Fin b → ℕ) (hocc : ∀ i, 0 < F i+Q i ∧ Even (F i))
    (χ' : ∀ i, Fin (Q i) → Bool) (u : Finset (Fin (2*d)))
    (δ : ℝ) (η : ℝ≥0∞) :
    let a (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
    let K p (β : ∀ i, Fin (F i) → Bool × Bool) i :=
      referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h p (a i)
    let N p (β : ∀ i, Fin (F i) → Bool × Bool) i := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K p β i).variation
    let V (β : ∀ i, Fin (F i) → Bool × Bool) i :=
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K n β i - K n' β i).variation
    let W (β : ∀ i, Fin (F i) → Bool × Bool) := ∑ l : Fin b, ∏ i,
        if i = l then V β i else N n β i + N n' β i
    (∑ α : Fin u.card → Bool × Bool, referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q)
        L hL M h n n' v R Q F χ' u α δ η) ≤
      ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) * (∑ β, W β) *
        referenceUV_torusRetainedSubsetBudget F u.card (1000*(2 : ℝ)^h) η := by
  classical
  intro a K N V W
  let E := ∀ i, Fin (F i) → Bool × Bool
  let Γ := 1000*(2 : ℝ)^h
  let c := (∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ))
  let d₀ := (u.card.factorial : ℝ)
  have hform (α : Fin u.card → Bool × Bool) :
      referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q)
        L hL M h n n' v R Q F χ' u α δ η =
        ENNReal.ofReal (c/d₀) * ∑ β : E, ∑ κ : (∀ i, Fin (F i) → Option (Fin u.card)),
          referenceUV_torusPlacementHistoryBudget F Γ η (W β) α β κ := by
    unfold referenceUV_torusOrderedBlockDifferenceBudget
    simp only [dite_eq_left hocc]
    unfold c d₀
    rw [div_div] <;> rfl
  simp_rw [hform]
  rw [← Finset.mul_sum]
  refine (mul_le_mul' le_rfl (referenceUV_torusPlacementHistoryBudget_sum_colors F Γ η W)).trans_eq ?_
  have hd : 0 < d₀ := by unfold d₀; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd' : ENNReal.ofReal d₀ = (u.card.factorial : ℝ≥0∞) := ENNReal.ofReal_natCast _
  simp only [← mul_assoc]
  rw [← hd',
    ← ENNReal.ofReal_mul (div_nonneg hc hd.le), div_mul_cancel₀ c hd.ne']

end TiltedIsing.Impl.RG
