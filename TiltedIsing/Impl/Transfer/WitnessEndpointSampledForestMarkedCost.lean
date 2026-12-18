-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import Mathlib.Tactic

/-! # Charging the forest displacement only to occupied marked slots -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped BigOperators

private theorem witnessEndpoint_sum_embedding_le {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (e i)) ≤ ∑ j, f j := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

private theorem witnessEndpoint_latticeDisplacement_sub_le (x y : ℤ × ℤ) :
    momentumNorm (rgIntegerDisplacement (x - y)) ≤
      momentumNorm (rgIntegerDisplacement x) + momentumNorm (rgIntegerDisplacement y) := by
  rw [rgIntegerDisplacement_sub', sub_eq_add_neg]
  have hneg (p : ℝ × ℝ) : momentumNorm (-p) = momentumNorm p := by
    simp [momentumNorm]
  simpa only [hneg] using
    firstIntegration_momentumNorm_add_le (rgIntegerDisplacement x) (-rgIntegerDisplacement y)

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. If only the marked input's slots may move,
the physical forest defect costs one distance moment per such slot.
A selected edge joining two moved slots uses their difference. The
bound counts only those slots and uses one common displacement radius.
It is independent of the number of unmarked occurrences. -/
theorem witnessEndpoint_sampledForestMarkedCost_le
    {q m : ℕ} (h : ContractionHistory q m) (u v : Fin q → ℤ × ℤ)
    (black white : Finset (Fin q)) (s κ d : ℝ) (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hu : ∀ i ∉ black, u i = 0) (hv : ∀ i ∉ white, v i = 0)
    (hU : ∀ i, momentumNorm (rgIntegerDisplacement (u i)) ≤ d)
    (hV : ∀ i, momentumNorm (rgIntegerDisplacement (v i)) ≤ d) :
    let bi := jetKernelOneStepHistoryBlackEmbedding h
    let wi := jetKernelOneStepHistoryWhiteEmbedding h
    let dist z := s * momentumNorm (rgIntegerDisplacement z)
    let loss z := dist z * Real.exp ((κ / 32) * Real.sqrt (dist z))
    (∑ i : Fin (q - m), dist (u (contractionResidualBlack h i))) +
      (∑ i : Fin (q - m), dist (v (contractionResidualWhite h i))) +
      (∑ i : Fin m, loss (u (bi i) - v (wi i))) ≤
        2 * (black.card + white.card : ℕ) * (s * d * Real.exp ((κ / 16) * Real.sqrt (s * d))) := by
  classical
  intro bi wi dist loss
  let E := Real.exp ((κ / 16) * Real.sqrt (s * d))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hn (z : ℤ × ℤ) : 0 ≤ dist z := mul_nonneg hs (momentumNorm_nonneg _)
  have hzero : dist 0 = 0 := by simp [dist, rgIntegerDisplacement, momentumNorm]
  have hsub (i k : Fin q) : dist (u i - v k) ≤ dist (u i) + dist (v k) := by
    simpa only [dist, mul_add] using
      mul_le_mul_of_nonneg_left (witnessEndpoint_latticeDisplacement_sub_le (u i) (v k)) hs
  have hExp (i k : Fin q) : Real.exp ((κ / 32) * Real.sqrt (dist (u i - v k))) ≤ E := by
    apply Real.exp_le_exp.mpr
    have hsqrt : Real.sqrt (dist (u i - v k)) ≤ 2 * Real.sqrt (s * d) := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hs hd)]
      calc
        _ ≤ dist (u i) + dist (v k) := hsub i k
        _ ≤ s * d + s * d := add_le_add (mul_le_mul_of_nonneg_left (hU i) hs)
          (mul_le_mul_of_nonneg_left (hV k) hs)
        _ ≤ 2 ^ 2 * (s * d) := by linarith [mul_nonneg hs hd]
    linarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ κ / 32 by positivity)]
  have hloss (i : Fin m) :
      loss (u (bi i) - v (wi i)) ≤ (dist (u (bi i)) + dist (v (wi i))) * E :=
    mul_le_mul (hsub _ _) (hExp _ _) (Real.exp_pos _).le (add_nonneg (hn _) (hn _))
  have hsU : (∑ i : Fin q, dist (u i)) ≤ (black.card : ℝ) * (s * d) := by
    rw [← Finset.sum_subset (Finset.subset_univ black) (fun i _ hi => by rw [hu i hi, hzero])]
    calc
      _ ≤ ∑ _i ∈ black, s * d := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hU i) hs
      _ = _ := by simp
  have hsV : (∑ i : Fin q, dist (v i)) ≤ (white.card : ℝ) * (s * d) := by
    rw [← Finset.sum_subset (Finset.subset_univ white) (fun i _ hi => by rw [hv i hi, hzero])]
    calc
      _ ≤ ∑ _i ∈ white, s * d := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV i) hs
      _ = _ := by simp
  let total := ((black.card + white.card : ℕ) : ℝ) * (s * d)
  have ht : 0 ≤ total := by dsimp only [total]; positivity
  have hsum : (∑ i : Fin q, dist (u i)) + (∑ i : Fin q, dist (v i)) ≤ total := by
    simpa only [total, Nat.cast_add, add_mul] using add_le_add hsU hsV
  have hres : (∑ i : Fin (q - m), dist (u (contractionResidualBlack h i))) +
      (∑ i : Fin (q - m), dist (v (contractionResidualWhite h i))) ≤ total :=
    (add_le_add (witnessEndpoint_sum_embedding_le (contractionResidualBlack h) _ (fun _ => hn _))
      (witnessEndpoint_sum_embedding_le (contractionResidualWhite h) _ (fun _ => hn _))).trans hsum
  have hSel : (∑ i : Fin m, loss (u (bi i) - v (wi i))) ≤ total * E := by
    refine (Finset.sum_le_sum fun i _ => hloss i).trans ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add (witnessEndpoint_sum_embedding_le bi _ (fun _ => hn _))
        (witnessEndpoint_sum_embedding_le wi _ (fun _ => hn _))).trans hsum)
      (Real.exp_pos _).le
  refine (add_le_add hres hSel).trans ?_
  calc
    _ ≤ total * E + total * E := add_le_add (le_mul_of_one_le_right ht hE) le_rfl
    _ = _ := by dsimp only [total, E]; ring

end TiltedIsing.Impl.Transfer
