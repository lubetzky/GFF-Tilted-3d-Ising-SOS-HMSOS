-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementContractionBound
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementMassBound
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairingSize
import Mathlib.Tactic

/-! # Summing the finitely many signed word selections at a vertex -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem contractFastWords_length_le {s j : ℕ} {z : ℝ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d))
    (N : ℕ) (hN : 1 ≤ N) (hM : (∑ i, 2 * ((M i).1 + 1)) ≤ N) :
    (contractFastWords j z M).length ≤ N * N ^ N := by
  classical
  let deg := fun i => (M i).1
  let n := ∑ i, (deg i + 1)
  have hn₂ : 2 * n ≤ N := by simpa only [n, Finset.mul_sum, deg] using hM
  have hn : n ≤ N := by omega
  have hslots : Fintype.card (PlaneSlot deg) ≤ N := by
    simpa [PlaneSlot, Fintype.card_sigma, deg] using hM
  have hem (d : Fin n) :
      Fintype.card (Fin (2 * (d.val + 1)) ↪ PlaneSlot deg) ≤ N ^ N := by
    refine (Fintype.card_le_of_injective
      (fun e : Fin (2 * (d.val + 1)) ↪ PlaneSlot deg => (e : _ → _))
      Function.Embedding.coe_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    have hd : 2 * (d.val + 1) ≤ N := by have := d.isLt; omega
    exact (Nat.pow_le_pow_left hslots _).trans (Nat.pow_le_pow_right hN hd)
  unfold contractFastWords
  simp only [List.length_flatMap, List.finRange, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _d : Fin n, N ^ N := by
      apply Finset.sum_le_sum
      intro d _
      refine (List.length_filterMap_le _ _).trans ?_
      rw [Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (by simpa only [Finset.card_univ, Fin.val_cast, deg] using hem d)
    _ = n * N ^ N := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hn

private theorem weightMass_contractFastWords_bound_of_mem {s j : ℕ} {z : ℝ}
    {M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)} {N : ℕ}
    (hN : 1 ≤ N) (hM : (∑ i, 2 * ((M i).1 + 1)) ≤ N)
    {W B : ℝ} (hB : 0 ≤ B)
    (h : ∀ L ∈ contractFastWords j z M, ‖L.2.weight‖ * W ≤ B) :
    (contractFastWords j z M).weightMass * W ≤ (N * (N : ℝ) ^ N) * B := by
  unfold TreeWords.weightMass
  rw [← List.sum_map_mul_right]
  refine (list_sum_map_le_length_mul _ _ B h).trans (mul_le_mul_of_nonneg_right ?_ hB)
  exact_mod_cast contractFastWords_length_le M N hN hM

/-- The node contraction, including the unary carry, spends polynomial
moments only on the finitely many incoming degrees and fields.
Its coefficient mass satisfies the multiproduct bound at any guarded
ratio of (6.43)–(6.45), pp. 52–53. -/
theorem contractChildren_mass_anchor_bound_of_dressingDefined {s j : ℕ} {z : ℝ}
    (hd : dressingDefined j z) (hz : 1 + z ≠ 0) (m N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Fin (s + 1) → TreeWords)
      (x : Fin (s + 1) → Position) (A R : ℝ),
      1 ≤ A → 0 ≤ R →
      (∀ M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d),
        (∀ i, M i ∈ P i) → (∑ i, 2 * ((M i).1 + 1)) ≤ N) →
      (∀ i M, M ∈ P i → ∀ t, FieldWithin (x i) R (M.2.field t)) →
      (∀ i M, M ∈ P i → ∀ t, fieldMass (M.2.field t) ≤ A) →
      (contractChildren j z P).weightMass *
          (∏ i, (1 + dist (realPosition (x i)) (realPosition (x 0))) ^ m) ≤
        C * ((A ^ 2 * (1 + R) ^ (2 * (m * (s + 1)))) ^ N) * ∏ i, (P i).weightMass := by
  obtain ⟨C, hC, hnode⟩ := contractFastWords_mem_anchor_bound_of_dressingDefined
    (s := s) hd hz m N hN
  let K := (N * (N : ℝ) ^ N) * C
  refine ⟨1 + K, by positivity, fun P x A R hA hR hval hwithin hmass => ?_⟩
  let W := ∏ i, (1 + dist (realPosition (x i)) (realPosition (x 0))) ^ m
  let B := (A ^ 2 * (1 + R) ^ (2 * (m * (s + 1)))) ^ N
  let T := ∏ i, (P i).weightMass
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := Finset.prod_nonneg (fun i _ => (P i).weightMass_nonneg)
  have hfast : (contractFastChildren j z P).weightMass * W ≤ K * B * T := by
    classical
    let M (k : ∀ i, Fin (P i).length) i := (P i).get (k i)
    have hget (k : ∀ i, Fin (P i).length) (i : Fin (s + 1)) : M k i ∈ P i :=
      List.get_mem _ _
    have hterm (k : ∀ i, Fin (P i).length) :
        (contractFastWords j z (M k)).weightMass * W ≤ K * B * ∏ i, ‖(M k i).2.weight‖ := by
      have h := weightMass_contractFastWords_bound_of_mem hN (hval (M k) (hget k))
        (W := W) (B := C * B * ∏ i, ‖(M k i).2.weight‖) (by positivity)
        (hnode (M k) x A R hA hR (hval (M k) (hget k))
          (fun i t => hwithin i _ (hget k i) t) (fun i t => hmass i _ (hget k i) t))
      exact h.trans_eq (by unfold K; ring)
    unfold contractFastChildren
    rw [TreeWords.weightMass_flatMap, Finset.sum_map_toList, Finset.sum_mul]
    calc
      _ ≤ ∑ k : ∀ i, Fin (P i).length, K * B * ∏ i, ‖(M k i).2.weight‖ :=
        Finset.sum_le_sum (fun k _ => hterm k)
      _ = K * B * T := by
        rw [← Finset.mul_sum]
        congr 1
        calc
          _ = ∏ i, ∑ t : Fin (P i).length, ‖((P i).get t).2.weight‖ :=
            (Fintype.prod_sum (fun i (t : Fin (P i).length) => ‖((P i).get t).2.weight‖)).symm
          _ = T := by
            apply Finset.prod_congr rfl
            intro i _
            have h := congrArg TreeWords.weightMass (List.ofFn_get (P i))
            simpa only [TreeWords.weightMass, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h
  have hcarry : (if s = 0 then P 0 else []).weightMass * W ≤ B * T := by
    by_cases hs : s = 0
    · subst s
      have hb : 1 ≤ B := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA)
        (one_le_pow₀ (by linarith)))
      have hW1 : W = 1 := by
        change (∏ i : Fin 1, (1 + dist (realPosition (x i)) (realPosition (x 0))) ^ m) = _
        simp
      have hT1 : T = (P 0).weightMass := by
        change (∏ i : Fin 1, (P i).weightMass) = _
        rw [Fin.prod_univ_one]
      simp only [ite_true, hW1, hT1, mul_one]
      exact le_mul_of_one_le_left (TreeWords.weightMass_nonneg (P 0)) hb
    · simpa only [ite_eq_right hs, TreeWords.weightMass, List.map_nil, List.sum_nil, zero_mul] using
        mul_nonneg hB hT
  unfold contractChildren
  rw [TreeWords.weightMass_append, add_mul]
  exact (add_le_add hcarry hfast).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Printed
