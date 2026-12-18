-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedCoherentLift
import Mathlib.Tactic

/-! # The first displacement moment in the pinned C.3 tree chart -/

public section

namespace TiltedIsing.Impl.Reference

/-- The distance of a vertex from the pinned root is bounded by its
rank times a first moment of the selected lines and the incoming
offsets. The bound applies to either orientation of each line. -/
theorem packet7C3CentralTree_translation_norm_le
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool)
    (y : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ) :
    let I := {i : Fin (n+1) // i ≠ root}
    let extend (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j,hj⟩ else 0
    let D (i : I) := if fwd i then y i + (d i - extend (p i)) else extend (p i) + (d i - y i)
    ∀ j, ‖extend j‖ ≤ (rank j : ℝ) * (1 + ∑ i : I, ‖d i‖) *
      ∏ i : I, (1 + ‖D i‖) := by
  classical
  intro I extend D
  let W := ∏ i : I, (1 + ‖D i‖)
  let U := 1 + ∑ i : I, ‖d i‖
  have hEach (i : I) : 1 ≤ 1 + ‖D i‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hW : 1 ≤ W := Finset.one_le_prod₀ fun i _ => hEach i
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hB (i : I) : ‖D i‖ + ‖d i‖ ≤ U*W := by
    have hD : 1 + ‖D i‖ ≤ W := by
      calc
        _ ≤ ∏ k : I, max (1 + ‖D k‖) 1 :=
          Finset.le_prod_max_one (Finset.mem_univ i) (fun k => 1 + ‖D k‖)
        _ = W := Finset.prod_congr rfl fun k _ => max_eq_left (hEach k)
    have hd : ‖d i‖ ≤ ∑ k : I, ‖d k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (d k)) (Finset.mem_univ i)
    calc
      ‖D i‖ + ‖d i‖ ≤ W + (∑ k : I, ‖d k‖) * W := by
        apply add_le_add (le_trans (le_add_of_nonneg_left (by norm_num)) hD)
        exact hd.trans (le_mul_of_one_le_right (by positivity) hW)
      _ = U*W := by dsimp only [U]; rw [add_mul, one_mul]
  intro j
  induction j using (measure rank).wf.induction with
  | h j ih =>
    by_cases hj : j = root
    · subst j
      rw [show extend root = 0 from dif_neg (not_ne_iff.mpr rfl), norm_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hU) (zero_le_one.trans hW)
    · let i : I := ⟨j, hj⟩
      have he : extend j = y i := dif_pos hj
      have hStep : ‖y i‖ ≤ ‖extend (p i)‖ + (‖D i‖ + ‖d i‖) := by
        by_cases hF : fwd i
        · have hEq : y i = extend (p i) + (D i - d i) := by
            simp only [D, ite_eq_left hF]
            abel
          rw [hEq]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        · have hEq : y i = extend (p i) + (d i - D i) := by
            simp only [D, ite_eq_right hF]
            abel
          rw [hEq]
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_sub_le _ _).trans_eq (add_comm _ _)))
      rw [he]
      have hRank : (rank (p i) : ℝ) + 1 ≤ (rank j : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (hp i))
      calc
        ‖y i‖ ≤ ‖extend (p i)‖ + (‖D i‖ + ‖d i‖) := hStep
        _ ≤ (rank (p i) : ℝ) * U * W + U*W :=
          add_le_add (ih (p i) (hp i)) (hB i)
        _ = ((rank (p i) : ℝ)+1)*U*W := by ring
        _ ≤ (rank j : ℝ)*U*W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRank hU) (zero_le_one.trans hW)

/-- A relative slow position, with its actual incoming slots, costs
one polynomial weight per selected displacement. The offsets and
the two incoming positions enter the coefficient linearly. -/
theorem packet7C3CentralTree_relativePosition_norm_le
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool)
    (y : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (a b : Fin (n+1)) (u v : ℝ × ℝ) :
    let I := {i : Fin (n+1) // i ≠ root}
    let extend (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j,hj⟩ else 0
    let D (i : I) := if fwd i then y i + (d i - extend (p i)) else extend (p i) + (d i - y i)
    ‖(u + extend a) - (v + extend b)‖ ≤
      (‖u‖ + ‖v‖ + ((rank a : ℝ) + (rank b : ℝ)) * (1 + ∑ i : I, ‖d i‖)) *
      ∏ i : I, (1 + ‖D i‖) := by
  classical
  intro I extend D
  let W := ∏ i : I, (1 + ‖D i‖)
  let U := 1 + ∑ i : I, ‖d i‖
  have hW : 1 ≤ W := Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
  have ha : ‖extend a‖ ≤ (rank a : ℝ) * U * W :=
    packet7C3CentralTree_translation_norm_le root rank p hp d fwd y a
  have hb : ‖extend b‖ ≤ (rank b : ℝ) * U * W :=
    packet7C3CentralTree_translation_norm_le root rank p hp d fwd y b
  calc
    _ ≤ (‖u‖ + ‖extend a‖) + (‖v‖ + ‖extend b‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (‖u‖ * W + (rank a : ℝ) * U * W) + (‖v‖ * W + (rank b : ℝ) * U * W) :=
      add_le_add (add_le_add (le_mul_of_one_le_right (norm_nonneg u) hW) ha)
        (add_le_add (le_mul_of_one_le_right (norm_nonneg v) hW) hb)
    _ = _ := by change _ = (‖u‖ + ‖v‖ + ((rank a : ℝ) + (rank b : ℝ)) * U) * W; ring

end TiltedIsing.Impl.Reference
