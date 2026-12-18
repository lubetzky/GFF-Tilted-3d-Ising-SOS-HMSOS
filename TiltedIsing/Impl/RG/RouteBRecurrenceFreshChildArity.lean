-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedMerger

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedArity

import Mathlib.Tactic

/-! # Full-word and strict products at the current child switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The fresh selected child contributes the chronological gain once.
For a full word, keep its unmarked cap explicitly. A strict allocation
uses only lower-order source caps and keeps all remaining ordinary factors. -/
theorem packet9_freshChildProduct_bounds
    {m r : ℕ} (D : InfraredShellData) (J l : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2)) {θ : ℝ} (hθ : 2 * θ ≤ 1 / 4)
    (B : Fin (r + 2) → ENNReal) (δ K C T S : ℝ) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    let w q t := packet9RouteBSubwordWeight D θ J q t * decay (1 / 4) ^ l
    let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    let q i := (item5AllocationSlots owner i).length - 1
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let ord := ENNReal.ofReal δ
    (∀ i, i ≠ k → i ∉ Set.range owner → B i ≤ ord) →
    (k ∉ Set.range owner → B k ≤ ENNReal.ofReal (C * g)) →
    (∀ i, i ≠ k → i ∈ Set.range owner → q i < m → B i ≤ ENNReal.ofReal (w (q i) (some 0) * K)) →
    (k ∈ Set.range owner → q k < m → B k ≤ ENNReal.ofReal (w (q k) none * K)) →
    (∀ i, i ≠ k → q i = m → B i ≤ ENNReal.ofReal (w m (some 0) * S)) →
    (q k = m → B k ≤ ENNReal.ofReal (w m none * T)) →
    ((item5AllocationSlots owner k).length = m + 1 →
      (∏ i, B i) ≤ ENNReal.ofReal (w m none * T) * ord ^ (r + 1)) ∧
    (∀ d, d ≠ k → (item5AllocationSlots owner d).length = m + 1 →
      (∏ i, B i) ≤ ENNReal.ofReal (w m (some 0) * S) * ENNReal.ofReal (C * g) * ord ^ r) ∧
    ((∀ i, (item5AllocationSlots owner i).length < m + 1) →
      ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) * (∏ i, B i) ≤
        ENNReal.ofReal (w m none * K ^ (m + 1) * max 1 C) * ord ^ inheritedOrdinaryCount owner k k) := by
  intro w g q p ord hOrd hKOrd hLower hKLower hFull hKFull
  have hEmpty (d : Fin (r + 2)) (hd : (item5AllocationSlots owner d).length = m + 1)
      (i : Fin (r + 2)) (hi : i ≠ d) : i ∉ Set.range owner := by
    intro hm
    obtain ⟨a, ha⟩ := hm
    have hp := List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)
    rw [allocationLength_eq_zero_of_full owner hd hi] at hp
    exact (Nat.lt_irrefl _) hp
  have hIndex (i : Fin (r + 2)) (hi : (item5AllocationSlots owner i).length = m + 1) :
      q i = m := by simp [q, hi]
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    have hrest : (∏ i ∈ Finset.univ.erase k, B i) ≤ ord ^ (r + 1) := by
      refine (Finset.prod_le_prod (g := fun _ => ord) (fun i hi => ?_)).trans_eq ?_
      · have hi' := Finset.ne_of_mem_erase hi
        exact hOrd i hi' (hEmpty k hk i hi')
      · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k)]
        simp
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_comm]
    exact mul_le_mul' (hKFull (hIndex k hk)) hrest
  · intro d hdk hd
    let I := (Finset.univ.erase k).erase d
    have hmem : d ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hdk, Finset.mem_univ _⟩
    have hrest : (∏ i ∈ I, B i) ≤ ord ^ r := by
      refine (Finset.prod_le_prod (g := fun _ => ord) (fun i hi => ?_)).trans_eq ?_
      · have hi' := Finset.ne_of_mem_erase hi
        exact hOrd i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (hEmpty d hd i hi')
      · rw [Finset.prod_const]
        unfold I
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ k)]
        simp
    calc
      _ = ((∏ i ∈ I, B i) * B d) * B k := by
        unfold I
        rw [Finset.prod_erase_mul _ _ hmem, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      _ ≤ (ord ^ r * ENNReal.ofReal (w m (some 0) * S)) * ENNReal.ofReal (C * g) :=
        mul_le_mul' (mul_le_mul' hrest (hFull d hdk (hIndex d hd))) (hKOrd (hEmpty d hd k hdk.symm))
      _ = _ := by ac_rfl
  · intro hstrict
    have hq i : q i < m := by
      have hi := hstrict i
      unfold q
      have hp := List.length_pos_of_mem (item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
      have hh := hstrict (owner 0)
      omega
    have hs := packet9_inheritedMerger_sum_le_of_uniformChildCaps D J l owner k hθ
      (fun (_ : Unit) => B) K C hK hC ord
    dsimp only at hs
    have hrest :
        ∀ (_ : Unit) i, i ≠ k → B i ≤
          if i ∈ Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner) then
            ENNReal.ofReal (w (q i)
              (if (if k ∈ Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner)
                then some k else none) = some i then none else some 0) * K)
          else ord := by
      intro _ i hi
      by_cases ha : i ∈ Set.range owner
      · have htag : (if k ∈ Set.range owner then some k else none) ≠ some i := by
          split
          · exact fun he => hi (Option.some.inj he).symm
          · simp
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ha, htag, ite_true, ite_false, q, w]
          using hLower i hi ha (hq i)
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ha, ite_false] using hOrd i hi ha
    have hmark :
        (∑ _ : Unit, B k) ≤
          if k ∈ Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner) then
            ENNReal.ofReal (w (q k)
              (if (if k ∈ Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner)
                then some k else none) = some k then none else some 0) * K)
          else ENNReal.ofReal (C * g) := by
      by_cases hk : k ∈ Set.range owner
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hk, ite_true, ite_false,
          Fintype.sum_unique] using hKLower hk (hq k)
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hk, ite_true, ite_false,
          Fintype.sum_unique] using hKOrd hk
    simpa only [Fintype.sum_unique, w] using hs hrest hmark

end TiltedIsing.Impl.RG.Weak51
end
