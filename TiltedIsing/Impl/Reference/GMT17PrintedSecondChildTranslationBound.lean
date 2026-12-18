-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairingSize
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedPlacement
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import Mathlib.Tactic

/-! # The signed parent response to translating one fixed child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Move the whole child at the specified insertion slot while keeping
the other point legs fixed. -/
def secondParentTranslateChild {s : ℕ} {degree : Fin s → ℕ}
    (U : PlaneSlot degree → Leg) (r : Fin s) (x : Position) (b : PlaneSlot degree) : Leg :=
  ((U b).1 + (if b.1 = r then x else 0), (U b).2)

private theorem translation_weight_le_anchor_product {s : ℕ} (r : Fin (s + 2)) (y : Position) :
    let h (i : Fin (s + 2)) := if i = r then y else 0
    (1 + ‖realPosition y‖) ^ 4 ≤ ∏ i : Fin (s + 2),
      (1 + dist (realPosition (h i)) (realPosition (h 0))) ^ 4 := by
  intro h
  let f (i : Fin (s + 2)) := (1 + dist (realPosition (h i)) (realPosition (h 0))) ^ 4
  have h₁ (i : Fin (s + 2)) : 1 ≤ f i :=
    one_le_pow₀ (le_add_of_nonneg_right dist_nonneg)
  have hf (i : Fin (s + 2)) : f i ≤ ∏ j, f j := by
    calc
      f i = ∏ j ∈ ({i} : Finset (Fin (s + 2))), f j := (Finset.prod_singleton _ _).symm
      _ ≤ _ := Finset.prod_mono_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun j _ => zero_le_one.trans (h₁ j)) (fun _ _ => le_rfl) (fun j _ _ => h₁ j)
  have hzero : realPosition (0 : Position) = 0 := by ext <;> simp [realPosition]
  by_cases hr : r = 0
  · subst r
    let i : Fin (s + 2) := (0 : Fin (s + 1)).succ
    have hi : h i = 0 := ite_eq_right (Fin.succ_ne_zero _)
    have h0 : h 0 = y := ite_eq_left rfl
    simpa only [f, hi, h0, hzero, dist_zero_left] using hf i
  · have h0 : h 0 = 0 := ite_eq_right (Ne.symm hr)
    have hi : h r = y := ite_eq_left rfl
    simpa only [f, hi, h0, hzero, dist_zero_right] using hf r

private theorem secondParentOrderedSymbol_le_pfaffian {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (U : PlaneSlot degree → Leg)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
    ‖parentOrderedSymbol C (fun b => planeFieldAt (U b)) e c k‖ ≤
      ‖planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D) (fun b => planeFieldAt (U b))‖ := by
  intro D
  unfold parentOrderedSymbol
  dsimp only
  split_ifs
  · rw [norm_zero]
    exact norm_nonneg _
  · have hs : ‖planeExternalSign D‖ = 1 := by simp [planeExternalSign, norm_pow]
    have ht (i : Fin (2 * (d + 1))) :
        ‖fieldSymbol (c i) (k i) (planeFieldAt (U (e i)))‖ ≤ 1 := by
      rw [fieldSymbol_point]
      split_ifs <;> simp [norm_positionCharacter]
    rw [norm_mul, norm_mul, hs, one_mul, norm_prod]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        (show (∏ i, ‖fieldSymbol (c i) (k i) (planeFieldAt (U (e i)))‖) ≤ 1 from
          Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ht i)) (norm_nonneg _)

private theorem secondParentChildTranslation_norm_summable {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (U : PlaneSlot degree → Leg) (r : Fin (s + 2))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    Summable (fun y : Position =>
      ‖parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (secondParentTranslateChild U r y b)) e c k‖) := by
  classical
  let D : PlaneWickDatum (s + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let M := 4 * (s + 2)
  obtain ⟨C, _, hline⟩ := dressedFieldCovariance_anchor_bound_of_dressingDefined hD hZ M
  let R := ∑ b : PlaneSlot degree, ‖realPosition (U b).1‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let B := max 1 (C * (1 + R) ^ M * (1 + R) ^ M)
  let N := fast.length + 1
  let K : ℝ := (((s + 2 : ℕ) : ℝ) ^ M) * ((N : ℝ) ^ N * B ^ N)
  let V (y : Position) := secondParentTranslateChild U r y
  let Φ (y : Position) (b : PlaneSlot degree) := planeFieldAt (V y b)
  let X (y : Position) (i : Fin (s + 2)) : Position := if i = r then y else 0
  have hF (y : Position) (b : PlaneSlot degree) : FieldWithin (X y b.1) R (Φ y b) := by
    apply FieldWithin.at
    change dist (realPosition (X y b.1)) (realPosition ((U b).1 + X y b.1)) ≤ R
    rw [realPosition_add, add_comm (realPosition (U b).1), dist_eq_norm, sub_add_cancel_left, norm_neg]
    exact Finset.single_le_sum (f := fun a => ‖realPosition (U a).1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have hb (y : Position) (i j : PlaneSlot degree) :
      ‖planeFieldCovariance (dressedLine 1 z) (Φ y i) (Φ y j)‖ *
        (1 + dist (realPosition (X y i.1)) (realPosition (X y j.1))) ^ M ≤ B := by
    have h := hline (X y i.1) (X y j.1) (Φ y i) (Φ y j) R R hR hR (hF y i)
      (fun a ha => dist_comm (realPosition (X y j.1)) (realPosition a.1) ▸ hF y j a ha)
    simp only [Φ, fieldMass_planeFieldAt, one_mul] at h
    exact h.trans (le_max_right _ _)
  have hK (y : Position) :
      ‖planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst fast (Φ y)‖ *
        (∏ i, (1 + dist (realPosition (X y i)) (realPosition (X y 0))) ^ 4) ≤ K :=
    groupedPfaffian_bounded_valence_of_line_bounds (s := s + 1)
      (dressedLine 1 z) Sigma.fst fast (Φ y) (fun i => realPosition (X y i))
        4 N (by omega) (Nat.le_succ _) (B := B) (le_max_left _ _) (hb y)
  have hW (y : Position) :
      ‖parentOrderedSymbol (dressedLine 1 z) (Φ y) e c k‖ * (1 + ‖realPosition y‖) ^ 4 ≤ K :=
    (mul_le_mul
      (secondParentOrderedSymbol_le_pfaffian (dressedLine 1 z) (V y) e c k)
      (translation_weight_le_anchor_product r y) (by positivity) (norm_nonneg _)).trans (hK y)
  refine (summable_inverse_fourth.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
  have h := (le_div_iff₀ (show 0 < (1 + ‖realPosition y‖) ^ 4 by positivity)).mpr (hW y)
  simpa only [div_eq_mul_inv] using h

/-- For one fixed branching parent, summing a single child's translation
against the conserving probe is absolutely convergent. The fixed-valence
decay estimate is applied to the signed parent, with all other positions
held fixed. -/
theorem secondParentChildTranslation_test_summable {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (U : PlaneSlot degree → Leg) (r : Fin (s + 2))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (q : Probe 2 (2 * (d + 1))) :
    Summable (fun y : Position => torusPairing q
      (parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (secondParentTranslateChild U r y b)) e q.color)) := by
  let V (y : Position) := secondParentTranslateChild U r y
  let F (y : Position) := parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (V y b)) e q.color
  have hb : Summable (fun y : Position => ‖F y 0‖) :=
    secondParentChildTranslation_norm_summable z hD hZ U r e q.color 0
  exact (torusPairing_hasSum_of_norm_bound q F
    (fun _ => continuous_parentOrderedSymbol _ _ _ _) hb
    (fun y k => (norm_parentOrderedSymbol_point_eq_at_zero _ (V y) e q.color k).le)).summable

end TiltedIsing.Impl.Reference.GMT17Printed
