-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementVertexBound
import Mathlib.Tactic

/-! # Finite pairing count for bounded valence -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem pfaffianTerms_mem_bounds {α : Type*} (fuel : ℕ) (fast : List α)
    (t : ℂ × List (α × α)) (ht : t ∈ pfaffianTerms fuel fast) :
    ‖t.1‖ = 1 ∧ t.2.length ≤ fuel := by
  induction fuel generalizing fast t with
  | zero =>
    cases fast with
    | nil =>
      obtain rfl := List.mem_singleton.mp ht
      simp
    | cons a rest => simp [pfaffianTerms] at ht
  | succ k ih =>
    cases fast with
    | nil =>
      obtain rfl := List.mem_singleton.mp ht
      simp
    | cons a rest =>
      obtain ⟨i, _, h⟩ := List.mem_flatMap.mp ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      have h := ih _ _ hu
      exact ⟨by simp [norm_mul, norm_pow, h.1], Nat.succ_le_succ h.2⟩

private theorem pfaffianTerms_length_le {α : Type*} (fuel : ℕ) (fast : List α)
    (N : ℕ) (hN : 1 ≤ N) (h : fast.length ≤ N) :
    (pfaffianTerms fuel fast).length ≤ N ^ fuel := by
  induction fuel generalizing fast with
  | zero => cases fast <;> simp [pfaffianTerms]
  | succ k ih =>
    cases fast with
    | nil => simpa only [pfaffianTerms, List.length_singleton] using one_le_pow₀ hN (n := k + 1)
    | cons a tail =>
      simp only [pfaffianTerms, List.length_flatMap, List.length_map, List.finRange, List.map_ofFn,
        List.sum_ofFn]
      calc
        _ ≤ ∑ _i : Fin tail.length, N ^ k :=
          Finset.sum_le_sum fun i _ =>
            ih _ ((List.length_eraseIdx_le _ _).trans (by simpa using Nat.le_of_succ_le h))
        _ = tail.length * N ^ k := by simp
        _ ≤ N ^ (k + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.le_trans (by simp) h)

private theorem list_sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ t ∈ l, f t ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm ((rest.length : ℝ) * B) B]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Uniform in the slot choices of any fixed valence cap. The estimate
is used for one finite tree at a time in (6.58), p. 58. -/
theorem groupedPfaffian_bounded_valence_of_line_bounds {α E : Type*} {s : ℕ}
    [PseudoMetricSpace E] (C : Leg → Leg → ℂ) (vertex : α → Fin (s + 1))
    (fast : List α) (F : α → PlaneField) (x : Fin (s + 1) → E)
    (m N : ℕ) (hN : 1 ≤ N) (hfast : fast.length ≤ N) (B : ℝ) (hB₁ : 1 ≤ B)
    (hB : ∀ a b, ‖planeFieldCovariance C (F a) (F b)‖ *
      (1 + dist (x (vertex a)) (x (vertex b))) ^ (m * (s + 1)) ≤ B) :
    ‖planeGroupedConnectedPfaffian C vertex fast F‖ *
        (∏ i, (1 + dist (x i) (x 0)) ^ m) ≤
      (((s + 1 : ℕ) : ℝ) ^ (m * (s + 1))) * ((N : ℝ) ^ N * B ^ N) := by
  have hB₀ := zero_le_one.trans hB₁
  refine (groupedPfaffian_anchor_product_bound_of_line_bounds C vertex fast F x m B hB₀ hB).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let l := pfaffianTerms fast.length fast
  have hp : (l.length : ℝ) ≤ (N : ℝ) ^ N := by
    have h := (pfaffianTerms_length_le fast.length fast N hN hfast).trans
      (Nat.pow_le_pow_right hN hfast)
    exact_mod_cast h
  calc
    _ ≤ l.length * B ^ N := by
      apply list_sum_map_le_length_mul
      intro t ht
      obtain ⟨hs, hl⟩ := pfaffianTerms_mem_bounds fast.length fast t ht
      rw [hs, one_mul]
      exact pow_le_pow_right₀ hB₁ (hl.trans hfast)
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

end TiltedIsing.Impl.Reference.GMT17Printed
