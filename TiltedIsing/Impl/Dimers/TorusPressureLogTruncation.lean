-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternPressure
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
public import TiltedIsing.Impl.Dimers.TorusPressureBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Continuous truncation of the logarithmic torus pressure

§5.1 [`sec:fat-determinant`]. The logarithmic singularities at the two liquid zeros are
handled by replacing log |μ| with log(max(1/(N+1), |μ|)). This replacement
is continuous everywhere. Its integral converges to the frozen free pressure;
nonzero finite-volume determinants are bounded above by its sampled sums.
-/

public section

open Classical MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- Continuous lower truncation of the source logarithmic symbol. The
positive threshold is `1/(N+1)` on the whole momentum plane. -/
@[expose] noncomputable def torusPressureTruncatedLog (w : LiquidHoneycombWeights)
    (N : ℕ) (k : ℝ × ℝ) : ℝ :=
  Real.log (max (1 / ((N : ℝ) + 1)) ‖kasteleynSymbol w k‖)

theorem continuous_torusPressureTruncatedLog (w : LiquidHoneycombWeights) (N : ℕ) :
    Continuous (torusPressureTruncatedLog w N) := by
  apply Real.continuousOn_log.comp_continuous
  · exact continuous_const.max (by fun_prop [kasteleynSymbol])
  · intro k
    exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1 / ((N : ℝ) + 1))
      (le_max_left _ _))

/-- The literal logarithm is below the continuous truncation off the zeros.
The nonzero premise is necessary because Mathlib defines log 0 = 0. -/
theorem logNorm_le_torusPressureTruncatedLog (w : LiquidHoneycombWeights)
    (N : ℕ) (k : ℝ × ℝ) (hk : kasteleynSymbol w k ≠ 0) :
    Real.log ‖kasteleynSymbol w k‖ ≤ torusPressureTruncatedLog w N k := by
  exact Real.log_le_log (norm_pos_iff.mpr hk) (le_max_right _ _)

/-- Clipping below at a threshold at most one decreases the absolute logarithm. -/
theorem abs_log_max_le {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) :
    |Real.log (max δ r)| ≤ |Real.log r| := by
  by_cases h : r ≤ δ
  · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (le_of_lt hδ) hδ1),
      abs_of_nonpos (Real.log_nonpos (le_of_lt hr) (h.trans hδ1))]
    exact neg_le_neg (Real.log_le_log hr h)
  · rw [max_eq_right (le_of_not_ge h)]

/-- Both liquid zero points have zero Lebesgue measure. -/
theorem kasteleynSymbol_ne_zero_ae_on_square (w : LiquidHoneycombWeights) :
    ∀ᵐ k ∂((volume.prod volume).restrict momentumSquare), kasteleynSymbol w k ≠ 0 := by
  have hplus : ∀ᵐ k ∂(volume.prod volume), k ≠ liquidRootPlus w := by
    exact ae_iff.mpr (by simp)
  have hminus : ∀ᵐ k ∂(volume.prod volume), k ≠ liquidRootMinus w := by
    exact ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet,
    ae_restrict_of_ae hplus, ae_restrict_of_ae hminus] with k hk hp hm
  intro hzero
  rcases (kasteleynSymbol_zero_iff_liquidRoots w k hk).mp hzero with h | h
  · exact hp h
  · exact hm h

/-- Truncations have an integrable bound independent of the level. -/
theorem torusPressureTruncatedLog_bound_ae (w : LiquidHoneycombWeights) (N : ℕ) :
    ∀ᵐ k ∂((volume.prod volume).restrict momentumSquare),
      ‖torusPressureTruncatedLog w N k‖ ≤ |Real.log ‖kasteleynSymbol w k‖| := by
  filter_upwards [kasteleynSymbol_ne_zero_ae_on_square w] with k hk
  rw [Real.norm_eq_abs]
  apply abs_log_max_le (by positivity) _ (norm_pos_iff.mpr hk)
  exact (div_le_one (by positivity : 0 < (N : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])

/-- At every nonzero symbol value, the continuous truncation eventually
agrees with the original logarithm. -/
theorem torusPressureTruncatedLog_eventually_eq (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) (hk : kasteleynSymbol w k ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      torusPressureTruncatedLog w N k = Real.log ‖kasteleynSymbol w k‖ := by
  have ht : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hk))] with N hN
  exact congrArg Real.log (max_eq_right (le_of_lt hN))

/-- The source free pressure is the limit of the normalized integrals of
continuous truncated logarithms. This is the truncation step of the torus
logarithmic Riemann-sum argument, with the actual frozen pressure. -/
theorem torusPressureTruncatedLog_integral_tendsto (w : LiquidHoneycombWeights) :
    Tendsto (fun N : ℕ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹) *
      ∫ k in momentumSquare, torusPressureTruncatedLog w N k ∂(volume.prod volume))
      atTop (𝓝 (freeDimerPressure w)) := by
  rw [freeDimerPressure_eq_pressureBoxIntegral]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence
    (fun k : ℝ × ℝ => |Real.log ‖kasteleynSymbol w k‖|)
  · intro N
    exact (continuous_torusPressureTruncatedLog w N).aestronglyMeasurable
  · exact (kasteleynLogNorm_integrableOn_momentumSquare w).norm
  · exact torusPressureTruncatedLog_bound_ae w
  · filter_upwards [kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    apply tendsto_const_nhds.congr'
    filter_upwards [torusPressureTruncatedLog_eventually_eq w k hk] with N hN
    exact hN.symm

/-- A finite product is bounded by the exponential of its truncated log
sum, including samples exactly at a zero. This avoids assigning a false
finite logarithm to a vanishing determinant. -/
theorem norm_prod_le_exp_sum_truncated_log {J : Type*} [Fintype J]
    (z : J → ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ‖∏ j, z j‖ ≤ Real.exp (∑ j, Real.log (max δ ‖z j‖)) := by
  rw [norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j _
    exact norm_nonneg _
  · intro j _
    rw [Real.exp_log (hδ.trans_le (le_max_left _ _))]
    exact le_max_right _ _

/-- The finite nonzero determinant logarithm is below the corresponding
truncated logarithmic product sum. -/
theorem log_norm_prod_le_sum_truncated_log {J : Type*} [Fintype J]
    (z : J → ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : ∏ j, z j ≠ 0) :
    Real.log ‖∏ j, z j‖ ≤ ∑ j, Real.log (max δ ‖z j‖) := by
  have h := Real.log_le_log (norm_pos_iff.mpr hz)
    (norm_prod_le_exp_sum_truncated_log z δ hδ)
  simpa only [Real.log_exp] using h

/-- Quantitative truncation error at a nonzero value. This estimate turns
a sampled reciprocal-symbol bound into control of the logarithmic tail. -/
theorem log_max_sub_log_le_div {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    0 ≤ Real.log (max δ r) - Real.log r ∧
      Real.log (max δ r) - Real.log r ≤ δ / r := by
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hr (le_max_right _ _))
  · by_cases h : δ ≤ r
    · rw [max_eq_right h, sub_self]
      positivity
    · rw [max_eq_left (le_of_not_ge h), ← Real.log_div (ne_of_gt hδ) (ne_of_gt hr)]
      exact (Real.log_le_sub_one_of_pos (div_pos hδ hr)).trans (by linarith)

/-- Sampled logarithmic truncation error is controlled by the actual
reciprocal symbol, with no integral interchange assumption. -/
theorem sum_truncatedLog_sub_log_le_reciprocal {J : Type*} [Fintype J]
    (w : LiquidHoneycombWeights) (N : ℕ) (grid : J → ℝ × ℝ)
    (hgrid : ∀ j, kasteleynSymbol w (grid j) ≠ 0) :
    0 ≤ (∑ j, torusPressureTruncatedLog w N (grid j)) -
      ∑ j, Real.log ‖kasteleynSymbol w (grid j)‖ ∧
    (∑ j, torusPressureTruncatedLog w N (grid j)) -
      (∑ j, Real.log ‖kasteleynSymbol w (grid j)‖) ≤
      (1 / ((N : ℝ) + 1)) * ∑ j, ‖(kasteleynSymbol w (grid j))⁻¹‖ := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun j _ =>
      (log_max_sub_log_le_div (by positivity) (norm_pos_iff.mpr (hgrid j))).1)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [torusPressureTruncatedLog, norm_inv, div_eq_mul_inv] using
      (log_max_sub_log_le_div (by positivity : 0 < 1 / ((N : ℝ) + 1))
        (norm_pos_iff.mpr (hgrid j))).2

end TiltedIsing.Impl.Dimers
