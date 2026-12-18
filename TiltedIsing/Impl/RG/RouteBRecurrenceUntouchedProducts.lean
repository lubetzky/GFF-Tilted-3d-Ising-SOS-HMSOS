-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedArity

import all TiltedIsing.Impl.RG.RouteBRecurrenceInheritedFullWord
import Mathlib.Tactic

/-! # Full-word and strict products for the untouched branches -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- A full source word visits one sourced child and (r+1) ordinary
siblings. Its tested product keeps the full incoming unmarked cap. -/
theorem packet9_untouchedFullProduct_le {m r : ℕ}
    (owner : Fin (m + 1) → Fin (r + 2)) (S E : Fin (r + 2) → ENNReal)
    (T δ : ENNReal)
    (hfull : (item5AllocationSlots owner (owner 0)).length = m + 1)
    (hS : S (owner 0) ≤ T) (hE : ∀ i, i ≠ owner 0 → E i ≤ δ) :
    (∏ i, if i ∈ Set.range owner then S i else E i) ≤ T * δ ^ (r + 1) := by
  have hr := fullAllocation_range (Nat.succ_pos m) owner (owner 0) hfull
  simp_rw [hr]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (owner 0))]
  rw [ite_eq_left rfl]
  refine mul_le_mul' hS ?_
  refine (Finset.prod_le_prod (g := fun _ => δ) fun i hi => ?_).trans_eq ?_
  · rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    exact hE i (Finset.ne_of_mem_erase hi)
  · simp

/-- The strict untouched allocation pays its nonroot pins using only
lower-order sourced caps and ordinary activities of unsourced children. -/
theorem packet9_untouchedStrictProduct_le {m r : ℕ}
    (D : InfraredShellData) (J l : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) {θ δ K : ℝ}
    (hθ : 2 * θ ≤ 1 / 4) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (S E : Fin (r + 2) → ENNReal) :
    let active := Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let w q := packet9RouteBSubwordWeight D θ J q (some 0) * decay (1 / 4) ^ l
    (∀ i ∈ active, S i ≤ ENNReal.ofReal (w ((item5AllocationSlots owner i).length - 1) * K)) →
    (∀ i ∉ active, E i ≤ ENNReal.ofReal δ) →
    ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) *
      (∏ i, if i ∈ Set.range owner then S i else E i) ≤
        ENNReal.ofReal (w m * K ^ (m + 1)) *
          ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner (owner 0) (owner 0)) := by
  intro active p w hS hE
  have ha i : i ∈ active ↔ i ∈ Set.range owner := by simp [active]
  let R (i : Fin (r + 2)) := if i ∈ Set.range owner then S i else E i
  have hsplit : (∏ i, R i) = (∏ i ∈ active, S i) * ∏ i ∈ Finset.univ \ active, E i := by
    rw [← Finset.prod_sdiff (f := R) (Finset.subset_univ active), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => ite_eq_left ((ha i).mp hi)
    · exact Finset.prod_congr rfl fun i hi => ite_eq_right (mt (ha i).mpr (Finset.mem_sdiff.mp hi).2)
  have hcount : (Finset.univ \ active).card = inheritedOrdinaryCount owner (owner 0) (owner 0) := by
    unfold inheritedOrdinaryCount
    congr 1
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, ha]
    constructor
    · intro hi
      have hne : i ≠ owner 0 := fun he => hi ⟨0, he.symm⟩
      have hz : item5AllocationSlots owner i = [] := by
        by_contra hn
        obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil _ hn
        exact hi ⟨v.val, v.property⟩
      exact ⟨hne, hne, by simp [hz]⟩
    · rintro ⟨_, _, hz⟩ ⟨v, hv⟩
      have hmem := item5AllocationSlots_mem owner i ⟨v, hv⟩
      rw [List.length_eq_zero_iff.mp hz] at hmem
      exact List.not_mem_nil hmem
  have hord : (∏ i ∈ Finset.univ \ active, E i) ≤
      ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner (owner 0) (owner 0)) := by
    refine (Finset.prod_le_prod fun i hi => hE i (Finset.mem_sdiff.mp hi).2).trans_eq ?_
    rw [Finset.prod_const, hcount, ENNReal.ofReal_pow hδ]
  have hm : active = Finset.univ.image owner := by
    ext i
    simp [ha]
  have hcard : active.card ≤ m + 1 := by
    rw [hm]
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := owner)
  have hp := packet9_testedMergerProduct_le_of_sourcedChildCaps D J l owner none
    (fun _ hi => by cases hi) hθ S (fun _ => K) (fun _ => zero_le_one.trans hK)
    (by simpa only [w, reduceCtorEq, ite_false] using hS)
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hp
  have hprod : (∏ _i ∈ active, K) ≤ K ^ (m + 1) := by
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hK hcard
  have hw : 0 ≤ w m := by
    have hs : 0 < infraredScale D J := div_pos D.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (pow_nonneg (decay_pos _).le _)
  have hb : ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) *
      (∏ i ∈ active, S i) ≤ ENNReal.ofReal (w m * K ^ (m + 1)) := by
    refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hprod hw
  change _ * (∏ i, R i) ≤ _
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul' hb hord

end TiltedIsing.Impl.RG.Weak51
end
