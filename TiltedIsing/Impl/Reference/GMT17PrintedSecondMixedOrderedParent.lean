-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedParentPairing
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import Mathlib.Tactic

/-! # Mixed quadratic cancellation with an ordered retained selection -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Attach the actual outgoing colours and momenta to the fixed-valence mixed
child cancellation. The ordered retained embedding selects every slow wave
once and the Pfaffian keeps the original order of its fast slots. -/
theorem secondMixedChild_ordered_parent_translation_zero
    {α : Type*} [Fintype α] [DecidableEq α] {s n : ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (vertex : Fin 2 ⊕ α → Fin (s + 1)) (root : Fin (s + 1))
    (hother : ∀ i, vertex (Sum.inr i) ≠ root)
    (fast : List (Fin 2 ⊕ α)) (hfast : fast.Nodup) (hn : fast ≠ [])
    (e : Fin n ↪ (Fin 2 ⊕ α)) (hslow : ∀ b, b ∉ fast ↔ b ∈ Set.range e)
    (c : Fin n → Fin 4) (k : Fin n → Momentum)
    (hk : ∀ j i, e j = Sum.inl i → k j ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        (planeGroupedConnectedPfaffian (dressedLine 1 z) vertex fast
          (fun b => planeFieldAt (secondMixedChildPlacedLeg u v x b)) *
        ∏ j, fieldSymbol (c j) (k j) (planeFieldAt (secondMixedChildPlacedLeg u v x (e j))))) 0 := by
  classical
  let V := secondMixedChildPlacedLeg u v
  let p : Fin 2 ⊕ α → Momentum := Function.extend e k 0
  have hp (j : Fin n) : p (e j) = k j := e.injective.extend_apply k 0 j
  let A (x : Position) (b : Fin 2 ⊕ α) :=
    if b ∈ fast then 1 else positionCharacter (-(p b)) (V x b).1
  have hk' (i : Fin 2) (hi : Sum.inl i ∉ fast) : p (Sum.inl i) ∈ allowedModes 2 := by
    obtain ⟨j, hj⟩ := (hslow _).mp hi
    rw [← hj, hp]
    exact hk j i hj
  by_cases hc : ∀ j, (V 0 (e j)).2 = c j
  · have hc' (x : Position) (j : Fin n) : (V x (e j)).2 = c j := by
      have h := hc j
      cases he : e j <;> simpa only [he, V, secondMixedChildPlacedLeg, Sum.elim_inl,
        Sum.elim_inr] using h
    have hfac (x : Position) (j : Fin n) :
        fieldSymbol (c j) (k j) (planeFieldAt (V x (e j))) = A x (e j) := by
      have hs := (hslow _).mpr ⟨j, rfl⟩
      rw [fieldSymbol_point, ite_eq_left (hc' x j)]
      simp only [A, ite_eq_right hs, hp]
    have hprod (x : Position) :
        (∏ j, fieldSymbol (c j) (k j) (planeFieldAt (V x (e j)))) =
          (∏ i : Fin 2, A x (Sum.inl i)) * ∏ i : α, A 0 (Sum.inr i) := by
      simp only [hfac]
      calc
        _ = ∏ b, A x b := by
          let S : Finset (Fin 2 ⊕ α) := Finset.univ.image e
          have hS (b : Fin 2 ⊕ α) : b ∈ S ↔ b ∉ fast := by
            rw [hslow]
            simp [S, Set.mem_range]
          rw [← Finset.prod_image e.injective.injOn]
          apply Finset.prod_subset (Finset.subset_univ S)
          intro b _ hb
          have hf : b ∈ fast := by
            by_contra hf
            exact hb ((hS b).mpr hf)
          simp [A, hf]
        _ = _ := by rw [Fintype.prod_sum_type]; rfl
    let B := ∏ i : α, A 0 (Sum.inr i)
    have H := (secondMixedChild_parent_translation_zero z hD hZ hz u v hcolor vertex root
      hother fast hfast hn (fun i => p (Sum.inl i)) hk').mul_right B
    rw [zero_mul] at H
    refine H.congr_fun fun x => ?_
    rw [hprod x]
    change _ = (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
      (planeGroupedConnectedPfaffian (dressedLine 1 z) vertex fast
        (fun b => planeFieldAt (V x b)) * (∏ i : Fin 2, A x (Sum.inl i))) * B
    ring
  · obtain ⟨j, hj⟩ := not_forall.mp hc
    have hzero (x : Position) : fieldSymbol (c j) (k j) (planeFieldAt (V x (e j))) = 0 := by
      rw [fieldSymbol_point]
      apply ite_eq_right
      intro heq
      apply hj
      cases he : e j <;> simpa only [he, V, secondMixedChildPlacedLeg, Sum.elim_inl,
        Sum.elim_inr] using heq
    refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    have hp₀ : (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (V x (e i)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hzero x)
    change _ * (_ * (∏ i, fieldSymbol (c i) (k i) (planeFieldAt (V x (e i))))) = 0
    rw [hp₀, mul_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
