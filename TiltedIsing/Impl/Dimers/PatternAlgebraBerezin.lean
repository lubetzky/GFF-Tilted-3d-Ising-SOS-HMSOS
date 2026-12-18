-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraBasic
import Mathlib.Tactic

/-!
# Matching expansion of pattern insertions

The finite determinant expansion used in the proof of Lemma 4.2 [`lem:pattern-algebra`].
All insertions use the black–white pair convention.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann

/-- Two pairs with the same black endpoint have a repeated exterior generator. -/
theorem bipartitePair_mul_eq_zero_of_black_eq {n : ℕ} (b w z : Fin n) :
    (pair b w : Algebra n) * pair b z = 0 := by
  unfold pair
  rw [mul_assoc, ← mul_assoc (psiW w),
    show psiW w * psiB b = -(psiB b * psiW w) from
      generator_anticommute n _ _, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
    show psiB b * psiB b = 0 from generator_sq_zero n _, zero_mul, zero_mul, neg_zero]

/-- A pair annihilates any product containing its black endpoint. -/
theorem bipartitePair_mul_list_eq_zero {n : ℕ} (b w : Fin n)
    (l : List (Fin n × Fin n)) (hb : b ∈ l.map Prod.fst) :
    (pair b w : Algebra n) * (l.map fun e => pair e.1 e.2).prod = 0 := by
  induction l with
  | nil => simp at hb
  | cons e l ih =>
    simp only [List.map_cons, List.mem_cons] at hb
    simp only [List.map_cons, List.prod_cons]
    rcases hb with hb | hb
    · rw [← mul_assoc, ← hb, bipartitePair_mul_eq_zero_of_black_eq, zero_mul]
    · rw [← mul_assoc, (pair_commute b w (pair e.1 e.2)).eq,
        mul_assoc, ih hb, mul_zero]

/-- Products with repeated black endpoints vanish before integration. -/
theorem bipartitePairList_eq_zero_of_not_nodup {n : ℕ}
    (l : List (Fin n × Fin n)) (hl : ¬ (l.map Prod.fst).Nodup) :
    ((l.map fun e => pair e.1 e.2).prod : Algebra n) = 0 := by
  induction l with
  | nil => simp at hl
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons, not_and_or] at hl
    simp only [List.map_cons, List.prod_cons]
    rcases hl with h | h
    · exact bipartitePair_mul_list_eq_zero e.1 e.2 l (not_not.mp h)
    · rw [ih h, mul_zero]

/-- Row-ordered determinant expansion, matching the direction black to white. -/
theorem bipartite_det_eq_sum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    K.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
      ∏ b, K b (σ b) := by
  rw [← Matrix.det_transpose K, Matrix.det_apply']
  rfl

/-- On a permutation extending the inserted edges, their scalar weights supply precisely the
rows removed from the free determinant. No division by weights is used. -/
theorem bipartiteInsertion_weight_product {n : ℕ}
    (l : List (Fin n × Fin n)) (hl : (l.map Prod.fst).Nodup)
    (W : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ e ∈ l, σ e.1 = e.2) :
    (l.map fun e => W e.1 e.2).prod * (∏ b, pairRows l W b (σ b)) =
      ∏ b, W b (σ b) := by
  classical
  have hw : (l.map fun e => W e.1 e.2) =
      (l.map Prod.fst).map (fun b => W b (σ b)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro e he
    simp [hσ e he]
  rw [hw, ← List.prod_toFinset _ hl]
  let B := (l.map Prod.fst).toFinset
  have hprod : (∏ b, pairRows l W b (σ b)) =
      ∏ b ∈ Finset.univ \ B, W b (σ b) := by
    rw [← Finset.prod_sdiff (s₁ := B) (s₂ := Finset.univ) (Finset.subset_univ B)]
    have hsel : (∏ b ∈ B, pairRows l W b (σ b)) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      rw [pairRows_apply_of_mem l hl W e he]
      simp [hσ e he]
    rw [hsel, mul_one]
    apply Finset.prod_congr rfl
    intro b hb
    rw [pairRows_apply_of_not_mem l W b]
    exact fun h => (Finset.mem_sdiff.mp hb).2 (List.mem_toFinset.mpr h)
  rw [hprod]
  exact Finset.prod_mul_prod_compl B (fun b => W b (σ b))

/-- A permutation incompatible with one inserted edge has a zero row factor. -/
theorem bipartiteInsertion_product_eq_zero {n : ℕ}
    (l : List (Fin n × Fin n)) (hl : (l.map Prod.fst).Nodup)
    (W : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hσ : ¬ ∀ e ∈ l, σ e.1 = e.2) :
    (∏ b, pairRows l W b (σ b)) = 0 := by
  classical
  push Not at hσ
  obtain ⟨e, he, hne⟩ := hσ
  apply Finset.prod_eq_zero (Finset.mem_univ e.1)
  rw [pairRows_apply_of_mem l hl W e he]
  simp [Ne.symm hne]

/-- The weighted insertion identity, valid also for repeated vertices and singular kernels.
The surviving permutations extend every inserted edge, and each black endpoint occurs once
(the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem bipartiteWeightedInsertion {n : ℕ} (l : List (Fin n × Fin n))
    (W : Matrix (Fin n) (Fin n) ℂ) :
    berezin n (((l.map fun e => W e.1 e.2).prod •
      (l.map fun e => pair e.1 e.2).prod) * bilinearExp n W) =
      ∑ σ : Equiv.Perm (Fin n),
        if (l.map Prod.fst).Nodup ∧ (∀ e ∈ l, σ e.1 = e.2) then
          (Equiv.Perm.sign σ : ℂ) * ∏ b, W b (σ b) else 0 := by
  classical
  by_cases hl : (l.map Prod.fst).Nodup
  · rw [smul_mul_assoc, map_smul, berezin_pair_list l hl W,
      bipartite_det_eq_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hσ : ∀ e ∈ l, σ e.1 = e.2
    · rw [if_pos ⟨hl, hσ⟩]
      rw [mul_left_comm, bipartiteInsertion_weight_product l hl W σ hσ]
    · simp only [hσ, and_false, ite_false]
      rw [bipartiteInsertion_product_eq_zero l hl W σ hσ, mul_zero, mul_zero]
  · rw [bipartitePairList_eq_zero_of_not_nodup l hl]
    simp [hl]

end TiltedIsing.Impl.Dimers

end
