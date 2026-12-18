-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Exhaustion of equations with summable spatial covariance rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

private theorem vacuumPlanar_norm_tsum_mul_le {I : Type*} (a f : I → ℂ)
    (ha : Summable fun y => ‖a y‖) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) :
    ‖∑' y, a y * f y‖ ≤ (∑' y, ‖a y‖) * M := by
  have hb := ha.mul_right M
  have hle (y : I) : ‖a y * f y‖ ≤ ‖a y‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)
  have hs := hb.of_nonneg_of_le (fun y => norm_nonneg (a y * f y)) hle
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle hb).trans_eq tsum_mul_right)

private def vacuumPlanar_finsetPicard {I : Type*} [DecidableEq I]
    (a : I → I → ℂ) (b : I → ℂ) (W : Finset I) : ℕ → I → ℂ
  | 0 => 0
  | k + 1 => fun z => if z ∈ W then b z -
      ∑ y ∈ W, a z y * vacuumPlanar_finsetPicard a b W k y else 0

private noncomputable def vacuumPlanar_latticePicard {I : Type*}
    (a : I → I → ℂ) (b : I → ℂ) : ℕ → I → ℂ
  | 0 => 0
  | k + 1 => fun z => b z - ∑' y, a z y * vacuumPlanar_latticePicard a b k y

/-- Finite spatial resolvent equations converge at every fixed site
under a strict summable row bound. Each finite equation uses the
original entries for pairs of sites in its window. The bounded
solutions may represent a fixed column of an absorbed covariance. -/
theorem vacuumPlanar_spatialResolvent_tendsto_of_rowMass
    {I : Type*} [DecidableEq I] (a : I → I → ℂ) (b v : I → ℂ)
    (u : Finset I → I → ℂ) {r M : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hM : 0 ≤ M)
    (ha : ∀ x, Summable fun y => ‖a x y‖)
    (hrMass : ∀ x, (∑' y, ‖a x y‖) ≤ r)
    (hv : ∀ x, v x = b x - ∑' y, a x y * v y)
    (hu : ∀ W x, u W x = if x ∈ W then b x - ∑ y ∈ W, a x y * u W y else 0)
    (hvu : ∀ W x, ‖u W x‖ ≤ M) (hvv : ∀ x, ‖v x‖ ≤ M) (x : I) :
    Tendsto (fun W => u W x) atTop (𝓝 (v x)) := by
  let p := vacuumPlanar_finsetPicard a b
  let q := vacuumPlanar_latticePicard a b
  have hp₀ (W : Finset I) (z : I) : p W 0 z = 0 := rfl
  have hp₁ (W : Finset I) (k : ℕ) (z : I) :
      p W (k+1) z = if z ∈ W then b z - ∑ y ∈ W, a z y * p W k y else 0 := rfl
  have hq₀ (z : I) : q 0 z = 0 := rfl
  have hq₁ (k : ℕ) (z : I) : q (k+1) z = b z - ∑' y, a z y * q k y := rfl
  have hfin (W : Finset I) (z : I) :
      (∑ y ∈ W, ‖a z y‖) ≤ r :=
    ((ha z).sum_le_tsum W (fun y _ => norm_nonneg _)).trans (hrMass z)
  have hp (k : ℕ) (W : Finset I) (z : I) : ‖p W k z - u W z‖ ≤ r^k * M := by
    induction k generalizing z with
    | zero => simpa only [hp₀, zero_sub, norm_neg, pow_zero, one_mul] using hvu W z
    | succ k ih =>
      have h := hu W z
      by_cases hz : z ∈ W
      · rw [ite_eq_left hz] at h
        rw [hp₁, ite_eq_left hz, h, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        rw [pow_succ', mul_assoc]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ y ∈ W, ‖a z y‖ * (r^k * M) := by
            apply Finset.sum_le_sum
            intro y _
            rw [norm_mul, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (ih y) (norm_nonneg _)
          _ ≤ r * (r^k * M) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hfin W z) (by positivity)
      · rw [ite_eq_right hz] at h
        rw [hp₁, ite_eq_right hz, h, sub_zero, norm_zero]
        positivity
  have hq (k : ℕ) (z : I) : ‖q k z - v z‖ ≤ r^k * M := by
    induction k generalizing z with
    | zero => simpa only [hq₀, zero_sub, norm_neg, pow_zero, one_mul] using hvv z
    | succ k ih =>
      have haV : Summable (fun y => a z y * v y) := by
        apply ((ha z).mul_right M).of_norm_bounded
        intro y
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hvv y) (norm_nonneg _)
      have haQ : Summable (fun y => a z y * q k y) := by
        apply ((ha z).mul_right (r^k * M + M)).of_norm_bounded
        intro y
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← sub_add_cancel (q k y) (v y)]
        exact (norm_add_le _ _).trans (add_le_add (ih y) (hvv y))
      have hs := haV.tsum_sub haQ
      simp_rw [← mul_sub] at hs
      calc
        _ = ‖∑' y, a z y * (v y - q k y)‖ := by
          rw [hq₁, hv z, sub_sub_sub_cancel_left, hs]
        _ ≤ (∑' y, ‖a z y‖) * (r^k * M) :=
          vacuumPlanar_norm_tsum_mul_le _ _ (ha z) (fun y => (norm_sub_rev _ _).trans_le (ih y))
        _ ≤ r^(k+1) * M := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrMass z) (by positivity)
  have hpq (k : ℕ) (z : I) : Tendsto (fun W => p W k z) atTop (𝓝 (q k z)) := by
    induction k generalizing z with
    | zero => simpa only [hp₀, hq₀] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset I => (0 : ℂ)) atTop (𝓝 0))
    | succ k ih =>
      let f (W : Finset I) (y : I) := if y ∈ W then a z y * p W k y else 0
      have hmem (y : I) : ∀ᶠ W : Finset I in atTop, y ∈ W := by
        filter_upwards [eventually_ge_atTop ({y} : Finset I)] with W hW
        exact Finset.singleton_subset_iff.mp hW
      have hf (y : I) : Tendsto (fun W => f W y) atTop (𝓝 (a z y * q k y)) := by
        apply ((ih y).const_mul (a z y)).congr'
        filter_upwards [hmem y] with W h
        exact (ite_eq_left h).symm
      have hm (W : Finset I) (y : I) : ‖f W y‖ ≤ ‖a z y‖ * (r^k * M + M) := by
        unfold f
        split_ifs
        · rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [← sub_add_cancel (p W k y) (u W y)]
          exact (norm_add_le _ _).trans (add_le_add (hp k W y) (hvu W y))
        · rw [norm_zero]
          positivity
      have hl := (tendsto_tsum_of_dominated_convergence ((ha z).mul_right (r^k * M + M))
        hf (Eventually.of_forall hm)).const_sub (b z)
      rw [hq₁]
      apply hl.congr'
      filter_upwards [hmem z] with W h
      rw [hp₁, ite_eq_left h]
      have he : (∑' y, f W y) = ∑ y ∈ W, a z y * p W k y := by
        rw [tsum_eq_sum (s := W) (fun y hy => ite_eq_right hy)]
        exact Finset.sum_congr rfl (fun y hy => ite_eq_left hy)
      rw [he]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => r^k * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).mul_const M
  obtain ⟨k, hk⟩ := (hpow.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hpq k x) (ε / 3) (by positivity)] with W hW
  calc
    dist (u W x) (v x) ≤ dist (u W x) (p W k x) +
        (dist (p W k x) (q k x) + dist (q k x) (v x)) := by
      simpa only [add_assoc] using dist_triangle4 (u W x) (p W k x) (q k x) (v x)
    _ < ε := by
      have h₁ : dist (u W x) (p W k x) ≤ r^k * M := by
        rw [dist_comm, dist_eq_norm]
        exact hp k W x
      have h₂ : dist (q k x) (v x) ≤ r^k * M := by
        rw [dist_eq_norm]
        exact hq k x
      linarith

end TiltedIsing.Impl.RG.Packet3

