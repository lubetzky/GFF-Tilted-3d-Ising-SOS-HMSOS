-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ContDiff SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def normalizationCutoff (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨n + 1, n + 2, by positivity, by linarith⟩

/-- Mean-corrected smooth cutoffs with a common bounded envelope and convergence
in the zeroth and first absolute moments. -/
private theorem normalization_approximation (f : 𝓢(Plane, ℝ)) (hf : (∫ x, f x) = 0) :
    ∃ F : ℕ → 𝓢(Plane, ℝ), ∃ B : Plane → ℝ,
      (∀ n, HasCompactSupport (F n) ∧ (∫ x, F n x) = 0) ∧
      Continuous B ∧ (∃ C : ℝ, ∀ x, B x ≤ C) ∧
      (∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k * B x)) ∧
      (∀ x, ‖f x‖ ≤ B x) ∧ (∀ n x, ‖F n x‖ ≤ B x) ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      (∀ k : ℕ, Tendsto (fun n => ∫ x, ‖x‖ ^ k * ‖F n x - f x‖) atTop (𝓝 0)) := by
  let b := (normalizationCutoff 0).normed (volume : Measure Plane)
  have hb := (normalizationCutoff 0).hasCompactSupport_normed (μ := volume)
  have hbs : ContDiff ℝ ∞ b := (normalizationCutoff 0).contDiff_normed
  let bs := hb.toSchwartzMap hbs
  let U (n : ℕ) (x : Plane) := normalizationCutoff n x * f x
  have hUs (n : ℕ) : ContDiff ℝ ∞ (U n) :=
    (normalizationCutoff n).contDiff.mul f.smooth'
  have hUc (n : ℕ) : HasCompactSupport (U n) :=
    (normalizationCutoff n).hasCompactSupport.mul_right
  have hUi (n : ℕ) : Integrable (U n) := (hUs n).continuous.integrable_of_hasCompactSupport (hUc n)
  have hUle (n : ℕ) (x : Plane) : ‖U n x‖ ≤ ‖f x‖ := by
    change ‖normalizationCutoff n x * f x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg ((normalizationCutoff n).nonneg)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((normalizationCutoff n).le_one)
  have hUlim (x : Plane) : Tendsto (fun n => U n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (⌈‖x‖⌉₊ : ℕ)] with n hn
    have hx : x ∈ Metric.closedBall (0 : Plane) (normalizationCutoff n).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hn).trans (by simp [normalizationCutoff]))
    simp [U, (normalizationCutoff n).one_of_mem_closedBall hx]
  let m (n : ℕ) := ∫ x, U n x
  have hm : Tendsto m atTop (𝓝 0) := by
    rw [← hf]
    exact tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (hUi n).aestronglyMeasurable) f.integrable.norm
      (fun n => Eventually.of_forall (hUle n)) (Eventually.of_forall hUlim)
  let C : ℝ := ∫ x, ‖f x‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hmle (n : ℕ) : ‖m n‖ ≤ C :=
    (norm_integral_le_integral_norm _).trans (integral_mono (hUi n).norm f.integrable.norm (hUle n))
  let F₀ (n : ℕ) (x : Plane) := U n x - m n * b x
  have hFc (n : ℕ) : HasCompactSupport (F₀ n) := (hUc n).sub hb.mul_left
  have hFs (n : ℕ) : ContDiff ℝ ∞ (F₀ n) := (hUs n).sub (contDiff_const.mul hbs)
  let F (n : ℕ) := (hFc n).toSchwartzMap (hFs n)
  let B (x : Plane) := ‖f x‖ + C * ‖b x‖
  have hB (x : Plane) : ‖f x‖ ≤ B x := le_add_of_nonneg_right (mul_nonneg hC (norm_nonneg _))
  have hB' (n : ℕ) (x : Plane) : ‖F n x‖ ≤ B x := by
    change ‖U n x - m n * b x‖ ≤ _
    calc
      _ ≤ ‖U n x‖ + ‖m n * b x‖ := norm_sub_le _ _
      _ ≤ B x := by
        dsimp only [B]
        rw [norm_mul (m n) (b x)]
        exact add_le_add (hUle n x) (mul_le_mul_of_nonneg_right (hmle n) (norm_nonneg _))
  have hBi (k : ℕ) : Integrable (fun x => ‖x‖ ^ k * B x) := by
    refine ((f.integrable_pow_mul volume k).add
      ((bs.integrable_pow_mul volume k).const_mul C)).congr (Eventually.of_forall fun x => ?_)
    change ‖x‖ ^ k * ‖f x‖ + C * (‖x‖ ^ k * ‖b x‖) = ‖x‖ ^ k * B x
    dsimp only [B]
    ring
  have hlim (x : Plane) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    change Tendsto (fun n => U n x - m n * b x) atTop (𝓝 (f x))
    simpa only [zero_mul, sub_zero] using (hUlim x).sub (hm.mul_const (b x))
  refine ⟨F, B, ?_, f.continuous.norm.add (hbs.continuous.norm.const_mul C),
    ?_, hBi, hB, hB', hlim, ?_⟩
  · intro n
    refine ⟨hFc n, ?_⟩
    change (∫ x, U n x - m n * b x) = _
    have hbi : Integrable b := bs.integrable
    rw [integral_sub (hUi n) (hbi.const_mul (m n)), integral_const_mul,
      (normalizationCutoff 0).integral_normed, mul_one, sub_self]
  · exact ⟨SchwartzMap.seminorm ℝ 0 0 f + C * SchwartzMap.seminorm ℝ 0 0 bs,
      fun x => add_le_add (SchwartzMap.norm_le_seminorm ℝ f x)
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ bs x) hC)⟩
  · intro k
    have h := tendsto_integral_of_dominated_convergence (fun x => 2 * (‖x‖ ^ k * B x))
      (f := fun _ : Plane => (0 : ℝ))
      (F := fun n x => ‖x‖ ^ k * ‖F n x - f x‖)
      (fun n => (continuous_norm.pow k |>.mul (((F n).continuous.sub f.continuous).norm)
        ).aestronglyMeasurable)
      ((hBi k).const_mul 2) ?_ ?_
    · simpa using h
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ‖x‖ ^ k * (‖F n x‖ + ‖f x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ ‖x‖ ^ k * (B x + B x) :=
          mul_le_mul_of_nonneg_left (add_le_add (hB' n x) (hB x)) (by positivity)
        _ = _ := by ring
    · filter_upwards with x
      simpa using (((hlim x).sub_const (f x)).norm.const_mul (‖x‖ ^ k))

end TiltedIsing.V2
