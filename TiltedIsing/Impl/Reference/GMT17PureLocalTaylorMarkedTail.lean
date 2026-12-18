-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMixedActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionBound
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialLog
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Summing a marked BBF response in the pinned norm -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

/-- The pinned activity of a finite linear sum is at most the sum
of the activities of its terms. -/
theorem pinnedWeightedActivity_sum_le {d : ℕ} {ι : Type*}
    (s : Finset ι) (Y : ι → Algebra d) {lam : ℝ} (hlam : 0 ≤ lam)
    (sw : Finset (Fin (2*d)) → ℝ≥0∞) (g : Fin (2*d)) :
    pinnedWeightedActivity lam sw (∑ i ∈ s, Y i) g ≤
      ∑ i ∈ s, pinnedWeightedActivity lam sw (Y i) g := by
  classical
  unfold pinnedWeightedActivity
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : g ∈ S
  · simp only [ite_eq_left hS, map_sum]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hlam _)), ← Finset.sum_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hlam _))) le_rfl
  · simp [hS]

/-- The coordinatewise series bound passes to the pinned activity
without requiring a topology on the exterior algebra. -/
theorem pinnedWeightedActivity_basisTsum_le {d : ℕ} (Y : ℕ → Algebra d)
    {lam : ℝ} (hlam : 0 ≤ lam) (sw : Finset (Fin (2*d)) → ℝ≥0∞) (g : Fin (2*d)) :
    pinnedWeightedActivity lam sw (basisTsum (monomialBasis d) Y) g ≤
      ∑' n, pinnedWeightedActivity lam sw (Y n) g := by
  classical
  unfold pinnedWeightedActivity
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : g ∈ S
  · simp only [ite_eq_left hS, coord_basisTsum]
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' (ofReal_norm_tsum_le _) le_rfl
  · simp [hS]

/-- Summing one changed endpoint at each possible vertex gives the
pinned response of the nonlinear shell logarithm. The activity of
that endpoint stays outside the geometric order sum. -/
theorem pinnedWeightedActivity_siteLogTail_defect_le_of_marked
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (W V : Algebra d)
    {lam : ℝ} (hlam : 0 ≤ lam) (sw : Finset (Fin (2*d)) → ℝ≥0∞)
    (g : Fin (2*d)) (E σ : ℝ≥0∞)
    (hmark : ∀ (n : ℕ) (i : Fin (n+2)),
      pinnedWeightedActivity lam sw (siteMixedLogCoefficient C
        (fun j => if j < i then W else if i = j then W - V else V)) g ≤ E * σ^(n+1)) :
    pinnedWeightedActivity lam sw (basisTsum (monomialBasis d)
      (fun n => siteLogCoefficient C W (n+2) - siteLogCoefficient C V (n+2))) g ≤
      E * ∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * σ^(n+1) := by
  refine (pinnedWeightedActivity_basisTsum_le _ hlam sw g).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [show n+2 = (n+1)+1 by omega, siteLogCoefficient_sub_eq_sum_endpointReplacements]
  refine (pinnedWeightedActivity_sum_le _ _ hlam sw g).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n+2), E * σ^(n+1) := Finset.sum_le_sum fun i _ => hmark n i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ac_rfl

/-- For a perturbative ratio at most one half, the marked order sum
costs at most six times that ratio. -/
theorem tsum_marked_geometric_le {σ : ℝ≥0∞} (hσ : σ ≤ ENNReal.ofReal (1/2)) :
    (∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * σ^(n+1)) ≤ 6 * σ := by
  have hhalf : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have hsum : HasSum (fun n : ℕ => ((n : ℝ)+2) * (1/2 : ℝ)^n) 6 := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hhalf).add
      ((hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left 2)
    convert h using 1
    · funext n
      ring
    · norm_num
  have hsix : (∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1/2))^n) = 6 := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
    exact tsum_congr fun n => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_cast
  calc
    _ = σ * ∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * σ^n := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun n => by rw [pow_succ]; ac_rfl
    _ ≤ σ * ∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1/2))^n :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n =>
        mul_le_mul' le_rfl (pow_le_pow_left' hσ n))
    _ = _ := by rw [hsix, mul_comm]

end TiltedIsing.Impl.Reference.SiteCluster
