-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedBBF
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Contracted occurrence capacity of a continuum shell placement -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- A compatible BBF history sees precisely the unused fermion slots
of each actual incoming block. This is the input to the tree count and is independent of the source labels. -/
theorem referenceUV_torusPlaced_capacity
    {r t : ℕ} {f : Fin r → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (i : Fin r) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    Nat.card {j : Fin m ⊕ Fin m // Sum.elim A.blackVertex A.whiteVertex j = i} =
      f i - (referenceUV_placedSlots κ i).card := by
  classical
  intro role m A
  let en := firstTreeBalancedRoleEnum role hb
  let ζ := jetKernelOneStepInputEnum f
  let F := fun j => if (ζ.symm j).1 = i then
    (if role j ≠ .external then 1 else 0 : ℕ) else 0
  have hh : (∑ j, F (en j)) =
      Nat.card {j : Fin m ⊕ Fin m // Sum.elim A.blackVertex A.whiteVertex j = i} := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [F]
    dsimp only [en]
    simp only [firstTreeBalancedRoleEnum_black, firstTreeBalancedRoleEnum_white,
      firstTreeBalancedRoleEnum_external, ne_eq, reduceCtorEq, not_false_eq_true,
      not_true_eq_false, ite_true, ite_false, ite_self, Finset.sum_const_zero, add_zero]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [A, ζ, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro j _ <;> congr 1
  rw [← hh, en.sum_comp F, ← ζ.sum_comp F]
  simp only [F, Equiv.symm_apply_apply, Fintype.sum_sigma]
  have hrole (k : Fin (f i)) :
      (if role (ζ ⟨i,k⟩) ≠ .external then 1 else 0 : ℕ) =
        if k ∉ referenceUV_placedSlots κ i then 1 else 0 := by
    simp only [role, ζ, referenceUV_torusPlacedRole, referenceUV_placedSlots, Equiv.symm_apply_apply,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(jetKernelOneStepInputEnum f).symm_apply_apply]
    cases hκ : κ i k with
    | none => cases hβ : (β i k).2 <;> simp [hκ, hβ]
    | some _ => simp [hκ]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    simp_rw [hrole]
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter (fun x : Fin (f i) =>
        x ∉ referenceUV_placedSlots κ i)) = (referenceUV_placedSlots κ i)ᶜ := by ext x; simp
    rw [hset, Finset.card_compl, Fintype.card_fin]
    rfl
  · intro b _ hbi
    simp [hbi]
  · simp

/-- Permuting the outgoing labels leaves every contracted occurrence
and every color of the outgoing slots fixed. -/
theorem referenceUV_torusPlacedRole_eq_of_slots_eq
    {r t t' : ℕ} {f : Fin r → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t))
    (κ' : ∀ i, Fin (f i) → Option (Fin t'))
    (h : referenceUV_placedSlots κ = referenceUV_placedSlots κ') :
    referenceUV_torusPlacedRole β κ = referenceUV_torusPlacedRole β κ' := by
  funext j
  let a := (jetKernelOneStepInputEnum f).symm j
  have hm : (κ a.1 a.2).isSome ↔ (κ' a.1 a.2).isSome := by
    have he := show a.2 ∈ referenceUV_placedSlots κ a.1 ↔
        a.2 ∈ referenceUV_placedSlots κ' a.1 by rw [h]
    simpa only [referenceUV_placedSlots, Finset.mem_filter, Finset.mem_univ, true_and] using he
  show (match κ a.1 a.2 with
      | some _ => FirstTreeFieldRole.external
      | none => if (β a.1 a.2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) =
    (match κ' a.1 a.2 with
      | some _ => FirstTreeFieldRole.external
      | none => if (β a.1 a.2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite)
  cases hk : κ a.1 a.2 <;> cases hk' : κ' a.1 a.2 <;> simp_all

/-- A balanced placement contracts two fields per black–white pair. -/
theorem referenceUV_torusPlaced_sum_capacity
    {r t : ℕ} {f : Fin r → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :
    (∑ i, (f i - (referenceUV_placedSlots κ i).card)) =
      2 * firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack := by
  classical
  let role := referenceUV_torusPlacedRole β κ
  let m := firstTreeRoleCount role .fastBlack
  let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
  let V := Sum.elim A.blackVertex A.whiteVertex
  have h (i : Fin r) : Nat.card {j // V j = i} =
      f i - (referenceUV_placedSlots κ i).card :=
    referenceUV_torusPlaced_capacity β κ hb i
  simp_rw [← h]
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv V)]
  simp [Nat.card_eq_fintype_card, role, two_mul]

/-- The tree assignment estimate applied to the actual torus
placement, with the exact complement capacity in each block. -/
theorem referenceUV_torusPlaced_histories_fourReserve
    {r t : ℕ} {f : Fin r → ℕ} (hr : 2 ≤ r)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :
    let role := referenceUV_torusPlacedRole β κ
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    2^r * Nat.card (JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) ≤
      (r-2).factorial * ∏ i, 4^(f i - (referenceUV_placedSlots κ i).card) := by
  intro role A
  have h := jetKernelOneStep_wick_histories_four_reserve A.blackVertex A.whiteVertex hr
  have he (i : Fin r) : Nat.card {j // Sum.elim A.blackVertex A.whiteVertex j = i} =
      f i - (referenceUV_placedSlots κ i).card := referenceUV_torusPlaced_capacity β κ hb i
  simpa only [he] using h

end TiltedIsing.Impl.RG
