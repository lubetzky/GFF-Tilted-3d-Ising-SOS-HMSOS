-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureCutoffQuadrature
import Mathlib.Tactic

/-! # Moving cutoffs for logarithmic pressure sums

The integral limit and quantitative sampled tail bound are kept separate:
the former uses dominated convergence, while the latter uses the actual
separated grid and the proved two-root reciprocal envelope.
-/

public section

open Classical MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- The actual normalized clipped-log pressure integral. -/
@[expose] noncomputable def pressureCutoffIntegral (w : LiquidHoneycombWeights) (δ : ℝ) : ℝ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * ∫ k in momentumSquare, pressureCutoffLog w δ k ∂(volume.prod volume)

/-- Dominated convergence for any positive vanishing cutoff sequence.
This helper permits the explicit grid-dependent threshold used below. -/
theorem pressureCutoffIntegral_tendsto_of_threshold (w : LiquidHoneycombWeights)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1) (hδlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => pressureCutoffIntegral w (δ n)) atTop (𝓝 (freeDimerPressure w)) := by
  rw [freeDimerPressure_eq_pressureBoxIntegral]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence
    (fun k : ℝ × ℝ => |Real.log ‖kasteleynSymbol w k‖|)
  · intro n
    exact (continuous_pressureCutoffLog w (δ n) (hδ n).1).aestronglyMeasurable
  · exact (kasteleynLogNorm_integrableOn_momentumSquare w).norm
  · intro n
    filter_upwards [kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    rw [Real.norm_eq_abs]
    exact abs_log_max_le (hδ n).1 (hδ n).2 (norm_pos_iff.mpr hk)
  · filter_upwards [kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    apply tendsto_const_nhds.congr'
    filter_upwards [hδlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hk))] with n hn
    exact (congrArg Real.log (max_eq_right hn.le)).symm

/-- The actual normalized sampled logarithmic symbol. -/
@[expose] noncomputable def pressureTaggedLogSum (w : LiquidHoneycombWeights)
    (m : ℕ) (τ₁ τ₂ : ℝ) : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
    Real.log ‖kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j)‖

/-- The sampled continuous clipped logarithm. -/
@[expose] noncomputable def pressureTaggedCutoffSum (w : LiquidHoneycombWeights)
    (m : ℕ) (τ₁ τ₂ δ : ℝ) : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
    pressureCutoffLog w δ (pressureTaggedGrid m τ₁ τ₂ i j)

/-- Quantitative finite-grid logarithmic tail, from the actual reciprocal
symbol sum. The absolute value also fixes the subtraction convention. -/
theorem pressureTaggedLogSum_cutoff_error_of_reciprocal_bound
    (w : LiquidHoneycombWeights) (m : ℕ) (τ₁ τ₂ δ R : ℝ) (hδ : 0 < δ)
    (hnz : ∀ i < m, ∀ j < m, kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j) ≠ 0)
    (hrec : ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      ‖(kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j))⁻¹‖) ≤ R) :
    |pressureTaggedLogSum w m τ₁ τ₂ - pressureTaggedCutoffSum w m τ₁ τ₂ δ| ≤ δ * R := by
  let E := fun i j => pressureCutoffLog w δ (pressureTaggedGrid m τ₁ τ₂ i j) -
    Real.log ‖kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j)‖
  have hpoint (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) :
      0 ≤ E i j ∧ E i j ≤ δ * ‖(kasteleynSymbol w (pressureTaggedGrid m τ₁ τ₂ i j))⁻¹‖ := by
    simpa only [E, pressureCutoffLog, norm_inv, div_eq_mul_inv] using
      log_max_sub_log_le_div hδ (norm_pos_iff.mpr (hnz i hi j hj))
  have heq : pressureTaggedCutoffSum w m τ₁ τ₂ δ - pressureTaggedLogSum w m τ₁ τ₂ =
      ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, E i j := by
    simp only [pressureTaggedLogSum, pressureTaggedCutoffSum, E,
      Finset.sum_sub_distrib, mul_sub]
  have hnonneg : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, E i j := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
      (hpoint i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).1))
  rw [abs_sub_comm, heq, abs_of_nonneg hnonneg]
  have hs := Finset.sum_le_sum (s := Finset.range m) (fun i hi =>
    Finset.sum_le_sum (s := Finset.range m) (fun j hj =>
      (hpoint i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).2))
  simp_rw [← Finset.mul_sum] at hs
  have hscaled := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((m : ℝ) ^ 2)⁻¹)
  apply hscaled.trans
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hrec hδ.le

end TiltedIsing.Impl.Dimers
