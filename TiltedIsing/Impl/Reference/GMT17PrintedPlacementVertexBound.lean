-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairings
import Mathlib.Tactic

/-! # Placement weight spent on connected lines -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native

private theorem one_add_list_sum_le_prod {α : Type*} (f : α → ℝ)
    (l : List α) (hf : ∀ a, 0 ≤ f a) :
    1 + (l.map f).sum ≤ (l.map fun a => 1 + f a).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hs : 0 ≤ (l.map f).sum := List.sum_nonneg fun u hu => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      exact hf b
    calc
      1 + (f a + (l.map f).sum) ≤ (1 + f a) * (1 + (l.map f).sum) := by
        nlinarith [mul_nonneg (hf a) hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hf a])

private theorem list_sum_le_of_mem {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (l : List α) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact le_add_of_nonneg_right (List.sum_nonneg fun r hr => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
        exact hf c)
    · exact (ih h).trans (le_add_of_nonneg_left (hf b))

private theorem list_prod_pow {α : Type*} (f : α → ℝ) (l : List α) (m : ℕ) :
    (l.map f).prod ^ m = (l.map fun a => f a ^ m).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, mul_pow, ih]

/-- The relative child translations are paid by moments of the actual
pairing lines. This bound uses only the connectedness in (6.58), p. 58. -/
theorem anchor_product_le_of_connected_pairing {α V E : Type*} [Fintype V]
    [PseudoMetricSpace E] (vertex : α → V) (pairs : List (α × α))
    (hc : (pairingGraph vertex pairs).reachableSetoid = ⊤) (x : V → E) (root : V) (m : ℕ) :
    (∏ i, (1 + dist (x i) (x root)) ^ m) ≤
      (Fintype.card V : ℝ) ^ (m * Fintype.card V) *
        (pairs.map fun e => (1 + dist (x (vertex e.1)) (x (vertex e.2))) ^
          (m * Fintype.card V)).prod := by
  let δ (e : α × α) := dist (x (vertex e.1)) (x (vertex e.2))
  let D := (pairs.map δ).sum
  let A := (pairs.map fun e => 1 + δ e).prod
  let N : ℝ := Fintype.card V
  have hN : 1 ≤ N := by
    letI : Nonempty V := ⟨root⟩
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    dsimp only [N]
    exact_mod_cast hn
  have hD : 0 ≤ D := List.sum_nonneg fun u hu => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
    exact dist_nonneg
  have hA : 1 + D ≤ A := one_add_list_sum_le_prod δ pairs (fun _ => dist_nonneg)
  have hsingle (i : V) : 1 + dist (x i) (x root) ≤ N * A := by
    have hdist := dist_le_card_mul_of_pairingGraph_connected vertex pairs hc x hD
      (fun _ he => list_sum_le_of_mem δ (fun _ => dist_nonneg) pairs he) i root
    calc
      1 + dist (x i) (x root) ≤ N * (1 + D) := by
        change dist (x i) (x root) ≤ N * D at hdist
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (zero_le_one.trans hN)
  calc
    _ ≤ ∏ _i : V, (N * A) ^ m := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (by positivity) (hsingle i) _)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_pow]
      unfold A N
      rw [list_prod_pow]

private theorem weighted_pairing_lines_le {α : Type*} (pairs : List (α × α))
    (f : α × α → ℂ) (g : α × α → ℝ) {B : ℝ}
    (hg : ∀ e, 0 ≤ g e) (hB : ∀ e, ‖f e‖ * g e ≤ B) :
    ‖(pairs.map f).prod‖ * (pairs.map g).prod ≤ B ^ pairs.length := by
  induction pairs with
  | nil => simp
  | cons a rest ih =>
    have hp : 0 ≤ (rest.map g).prod := List.prod_nonneg fun u hu => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
      exact hg e
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
    calc
      _ = (‖(rest.map f).prod‖ * (rest.map g).prod) * (‖f a‖ * g a) := by ring
      _ ≤ _ := mul_le_mul ih (hB a) (mul_nonneg (norm_nonneg _) (hg a))
        ((mul_nonneg (norm_nonneg _) hp).trans ih)

/-- Weighted rooted bound for one grouped node contraction in (6.58),
p. 58. The finite pairing count and line powers can depend on the fast
slots. The argument applies to grouped field covariances. -/
theorem groupedPfaffian_anchor_product_bound_of_line_bounds {α E : Type*} {s : ℕ}
    [PseudoMetricSpace E] (C : Leg → Leg → ℂ) (vertex : α → Fin (s + 1))
    (fast : List α) (F : α → PlaneField) (x : Fin (s + 1) → E)
    (m : ℕ) (B : ℝ) (hB₀ : 0 ≤ B)
    (hB : ∀ a b, ‖planeFieldCovariance C (F a) (F b)‖ *
      (1 + dist (x (vertex a)) (x (vertex b))) ^ (m * (s + 1)) ≤ B) :
    ‖planeGroupedConnectedPfaffian C vertex fast F‖ *
        (∏ i, (1 + dist (x i) (x 0)) ^ m) ≤
      (((s + 1 : ℕ) : ℝ) ^ (m * (s + 1))) *
        ((pfaffianTerms fast.length fast).map fun t => ‖t.1‖ * B ^ t.2.length).sum := by
  let W := ∏ i, (1 + dist (x i) (x 0)) ^ m
  let N := ((s + 1 : ℕ) : ℝ) ^ (m * (s + 1))
  let K (e : α × α) := planeFieldCovariance C (F e.1) (F e.2)
  let U (e : α × α) := (1 + dist (x (vertex e.1)) (x (vertex e.2))) ^ (m * (s + 1))
  let f (t : ℂ × List (α × α)) :=
    if (pairingGraph vertex t.2).reachableSetoid = ⊤ then t.1 * (t.2.map K).prod else 0
  let g (t : ℂ × List (α × α)) := N * (‖t.1‖ * B ^ t.2.length)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hterm (t : ℂ × List (α × α)) : ‖f t‖ * W ≤ g t := by
    by_cases ht : (pairingGraph vertex t.2).reachableSetoid = ⊤
    · have hp : W ≤ N * (t.2.map U).prod := by
        simpa only [W, N, U, Fintype.card_fin] using
          anchor_product_le_of_connected_pairing vertex t.2 ht x 0 m
      rw [show f t = t.1 * (t.2.map K).prod from ite_eq_left ht, norm_mul]
      calc
        _ ≤ (‖t.1‖ * ‖(t.2.map K).prod‖) * (N * (t.2.map U).prod) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = N * (‖t.1‖ * (‖(t.2.map K).prod‖ * (t.2.map U).prod)) := by ring
        _ ≤ g t := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (weighted_pairing_lines_le t.2 K U (fun _ => by dsimp only [U]; positivity)
              (fun e => hB e.1 e.2)) (norm_nonneg _)) hN
    · rw [show f t = 0 from ite_eq_right ht, norm_zero, zero_mul]
      dsimp only [g]
      positivity
  let l := pfaffianTerms fast.length fast
  have hnorm : ‖(l.map f).sum‖ * W ≤ (l.map g).sum := by
    induction l with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) hW).trans
        (by rw [add_mul]; exact add_le_add (hterm t) ih)
  rw [planeGroupedConnectedPfaffian_eq_connected_terms]
  simpa only [l, f, K, W, g, List.sum_map_mul_left, N] using hnorm

end TiltedIsing.Impl.Reference.GMT17Printed
