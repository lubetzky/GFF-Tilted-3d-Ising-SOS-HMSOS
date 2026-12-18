-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingTestExpansion
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondChildTranslationBound
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderSupport
import all TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementWeights
import all TiltedIsing.Impl.Reference.GMT17NativeLineMajorant
import Mathlib.Tactic

/-! # Fixed-valence majorant for joint child translations -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondParentJointWeight_summable (s : ℕ) :
    Summable (fun y : Fin s → Position => (∏ i, (placementWeight (y i)) ^ 4)⁻¹) := by
  let f (_ : Fin s) (x : Position) := ((placementWeight x) ^ 4)⁻¹
  have h₀ (i : Fin s) (x : Position) : 0 ≤ f i x := by
    unfold f
    positivity
  have hf (i : Fin s) : Summable (f i) := summable_inverse_fourth
  refine (summable_fin_product (P := fun _ : Fin s => Position) f h₀ hf).congr fun y => ?_
  exact Finset.prod_inv_distrib (s := Finset.univ) (fun i : Fin s => (placementWeight (y i)) ^ 4)

/-- At fixed child words and valences, the full signed parent symbol
is absolutely summable over the joint relative translations. -/
theorem secondParentRelativeSymbol_norm_summable {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (U : PlaneSlot degree → Leg)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    Summable (fun y : Fin s → Position =>
      ‖parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (secondParentPlacedLegs U y b)) e c k‖) := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let M := 4 * (s + 1)
  obtain ⟨C, _, hline⟩ := dressedFieldCovariance_anchor_bound_of_dressingDefined hD hZ M
  let R := ∑ b : PlaneSlot degree, ‖realPosition (U b).1‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let B := max 1 (C * (1 + R) ^ M * (1 + R) ^ M)
  let N := fast.length + 1
  let K : ℝ := (((s + 1 : ℕ) : ℝ) ^ M) * ((N : ℝ) ^ N * B ^ N)
  let V (y : Fin s → Position) := secondParentPlacedLegs U y
  let Φ (y : Fin s → Position) (b : PlaneSlot degree) := planeFieldAt (V y b)
  let X (y : Fin s → Position) (i : Fin (s + 1)) : Position := Fin.cases 0 y i
  have hF (y : Fin s → Position) (b : PlaneSlot degree) : FieldWithin (X y b.1) R (Φ y b) := by
    apply FieldWithin.at
    change dist (realPosition (X y b.1)) (realPosition ((U b).1 + X y b.1)) ≤ R
    rw [realPosition_add, add_comm (realPosition (U b).1), dist_eq_norm, sub_add_cancel_left, norm_neg]
    exact Finset.single_le_sum (f := fun a => ‖realPosition (U a).1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have hb (y : Fin s → Position) (i j : PlaneSlot degree) :
      ‖planeFieldCovariance (dressedLine 1 z) (Φ y i) (Φ y j)‖ *
        (1 + dist (realPosition (X y i.1)) (realPosition (X y j.1))) ^ M ≤ B := by
    have h := hline (X y i.1) (X y j.1) (Φ y i) (Φ y j) R R hR hR (hF y i)
      (fun a ha => dist_comm (realPosition (X y j.1)) (realPosition a.1) ▸ hF y j a ha)
    simp only [Φ, fieldMass_planeFieldAt, one_mul] at h
    exact h.trans (le_max_right _ _)
  have hK (y : Fin s → Position) :
      ‖planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst fast (Φ y)‖ *
        (∏ i, (1 + dist (realPosition (X y i)) (realPosition (X y 0))) ^ 4) ≤ K :=
    groupedPfaffian_bounded_valence_of_line_bounds (s := s)
      (dressedLine 1 z) Sigma.fst fast (Φ y) (fun i => realPosition (X y i))
        4 N (by omega) (Nat.le_succ _) (B := B) (le_max_left _ _) (hb y)
  let W (y : Fin s → Position) := ∏ i : Fin s, (placementWeight (y i)) ^ 4
  have hW (y : Fin s → Position) :
      (∏ i, (1 + dist (realPosition (X y i)) (realPosition (X y 0))) ^ 4) = W y := by
    have hzero : realPosition (0 : Position) = 0 := by ext <;> simp [realPosition]
    rw [Fin.prod_univ_succ]
    simp only [X, Fin.cases_zero, Fin.cases_succ, hzero, dist_self, add_zero, one_pow, one_mul,
      dist_zero_right, W, placementWeight]
  have hInv : Summable (fun y : Fin s → Position => (W y)⁻¹) :=
    secondParentJointWeight_summable s
  refine (hInv.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
  have hp : 0 < W y := Finset.prod_pos fun i _ =>
    pow_pos (zero_lt_one.trans_le (one_le_placementWeight _)) _
  have hb := mul_le_mul_of_nonneg_right
    (secondParentOrderedSymbol_le_pfaffian (dressedLine 1 z) (V y) e c k) hp.le
  rw [← hW y] at hb
  have h := (le_div_iff₀ hp).mpr (by simpa only [hW] using hb.trans (hK y))
  simpa only [div_eq_mul_inv] using h

end TiltedIsing.Impl.Reference.GMT17Printed
