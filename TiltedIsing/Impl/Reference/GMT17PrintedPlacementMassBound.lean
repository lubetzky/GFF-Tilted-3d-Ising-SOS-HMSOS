-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPrepareBound
import Mathlib.Tactic

/-! # Absolute mass of the coefficients of a placed tree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The sum of the coefficient norms in a finite word polynomial. -/
noncomputable def TreeWords.weightMass (P : TreeWords) : ℝ :=
  (P.map fun M => ‖M.2.weight‖).sum

theorem TreeWords.weightMass_nonneg (P : TreeWords) : 0 ≤ P.weightMass := by
  unfold TreeWords.weightMass
  exact List.sum_nonneg (fun c hc => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact norm_nonneg a.2.weight)

theorem TreeWords.weightMass_append (P Q : TreeWords) :
    (P ++ Q).weightMass = P.weightMass + Q.weightMass := by
  simp only [TreeWords.weightMass, List.map_append, List.sum_append]

theorem TreeWords.weightMass_flatMap {α : Type*} (l : List α) (P : α → TreeWords) :
    TreeWords.weightMass (l.flatMap P) = (l.map fun a => (P a).weightMass).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, weightMass_append, ih, List.map_cons, List.sum_cons]

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem weightMass_remainderAt_le (d : ℕ) (c : ℂ) (w : Fin (2 * (d + 1)) → Leg) :
    (remainderAt d c w).weightMass ≤ 3 * ‖c‖ := by
  rcases d with _ | _ | d
  · simp only [remainderAt, TreeWords.weightMass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith [norm_nonneg c]
  · simp [remainderAt, TreeWords.weightMass]
    linarith
  · simp only [remainderAt, TreeWords.weightMass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith [norm_nonneg c]

private theorem weightMass_resolved_remainder_le (d : ℕ) (M : PlaneGroupedMonomial d)
    (z A : ℝ) (hA : 1 ≤ A) (hd : 2 * (d + 1) ≤ 4)
    (hM : ∀ i, fieldMass (M.field i) ≤ A) :
    TreeWords.weightMass ((Fintype.piFinset fun i => (M.field i).support).toList.flatMap fun w =>
      remainderAt d (rescaleEven z d * M.weight * ∏ i, M.field i (w i)) w) ≤
        3 * ‖rescaleEven z d‖ * ‖M.weight‖ * A ^ 4 := by
  classical
  rw [TreeWords.weightMass_flatMap, Finset.sum_map_toList]
  calc
    _ ≤ ∑ w ∈ Fintype.piFinset (fun i => (M.field i).support),
        3 * ‖rescaleEven z d‖ * ‖M.weight‖ * ∏ i, ‖M.field i (w i)‖ := by
      apply Finset.sum_le_sum
      intro w _
      simpa only [norm_mul, norm_prod, mul_assoc] using
        weightMass_remainderAt_le d (rescaleEven z d * M.weight * ∏ i, M.field i (w i)) w
    _ = 3 * ‖rescaleEven z d‖ * ‖M.weight‖ * ∏ i, fieldMass (M.field i) := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.prod_univ_sum (fun i => (M.field i).support)
        (fun i a => ‖M.field i a‖)).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ ∏ _i : Fin (2 * (d + 1)), A :=
          Finset.prod_le_prod₀ (fun _ _ => fieldMass_nonneg _) (fun i _ => hM i)
        _ = A ^ (2 * (d + 1)) := by simp
        _ ≤ _ := pow_le_pow_right₀ hA hd

/-- The finite support sum in the exact preparation is bounded by the
product of the child field masses. The scalar factor is the rescaling
from (6.46), p. 53. -/
theorem weightMass_prepareWord_le (z A : ℝ) (hA : 1 ≤ A)
    (M : Σ d : ℕ, PlaneGroupedMonomial d) (hM : ∀ i, fieldMass (M.2.field i) ≤ A) :
    (prepareWord z M).weightMass ≤ 3 * ‖rescaleEven z M.1‖ * ‖M.2.weight‖ * A ^ 4 := by
  obtain ⟨d, M⟩ := M
  rcases d with _ | _ | d
  · exact weightMass_resolved_remainder_le 0 M z A hA (by norm_num) hM
  · exact weightMass_resolved_remainder_le 1 M z A hA (by norm_num) hM
  · simp only [prepareWord, TreeWords.weightMass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [norm_mul]
    have hh : 1 ≤ 3 * A ^ 4 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hA)
    exact (le_mul_of_one_le_right (by positivity) hh).trans_eq (by ring)

/-- Preparation at bounded valence pays one fixed scalar bound over the
possible rescaling factors. The finite support choices are included. -/
theorem weightMass_prepareWords_le (z A : ℝ) (hA : 1 ≤ A) (P : TreeWords) (N : ℕ)
    (hval : ∀ M ∈ P, M.1 < N) (hM : ∀ M ∈ P, ∀ i, fieldMass (M.2.field i) ≤ A) :
    TreeWords.weightMass (P.flatMap (prepareWord z)) ≤
      (3 * (∑ d ∈ Finset.range N, ‖rescaleEven z d‖) * A ^ 4) * P.weightMass := by
  rw [TreeWords.weightMass_flatMap, TreeWords.weightMass, ← List.sum_map_mul_left]
  apply list_sum_map_le
  intro M hP
  have hr : ‖rescaleEven z M.1‖ ≤ ∑ d ∈ Finset.range N, ‖rescaleEven z d‖ :=
    Finset.single_le_sum (fun d _ => norm_nonneg (rescaleEven z d)) (Finset.mem_range.mpr (hval M hP))
  refine (weightMass_prepareWord_le z A hA M (hM M hP)).trans ?_
  calc
    _ ≤ 3 * (∑ d ∈ Finset.range N, ‖rescaleEven z d‖) * ‖M.2.weight‖ * A ^ 4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (by norm_num)) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
