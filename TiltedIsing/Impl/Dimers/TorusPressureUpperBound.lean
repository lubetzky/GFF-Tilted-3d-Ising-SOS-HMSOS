-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureTaggedDeterminant
import Mathlib.Tactic

/-! # The logarithmic pressure upper bound without zero separation

Continuous clipping controls every determinant norm, including a vanishing
one. The upper exponential rate is the frozen pressure for arbitrary tag
sequences; no good-grid separation premise is needed for this direction.
-/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- Determinant norm bound by the sampled clipped logarithm, without a
nonzero-determinant assumption. -/
theorem squareTorusTwistedDet_norm_le_exp_taggedCutoffSum
    (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ δ : ℝ) (hδ : 0 < δ) :
    ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂))‖ ≤
      Real.exp ((((n + 3 : ℕ) : ℝ) ^ 2) * pressureTaggedCutoffSum w (n + 3) τ₁ τ₂ δ) := by
  have h := norm_prod_le_exp_sum_truncated_log
    (fun k : Fin (n + 3) × Fin (n + 3) =>
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ k.1.val k.2.val)) δ hδ
  rw [Fintype.prod_prod_type, Fintype.sum_prod_type] at h
  have hsum : (∑ i : Fin (n + 3), ∑ j : Fin (n + 3),
      Real.log (max δ ‖kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i.val j.val)‖)) =
      ∑ i ∈ Finset.range (n + 3), ∑ j ∈ Finset.range (n + 3),
        pressureCutoffLog w δ (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hsum] at h
  rw [squareTorusTwistedDet_eq_taggedProduct]
  unfold pressureTaggedCutoffSum
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (((n + 3 : ℕ) : ℝ) ^ 2) ≠ 0), one_mul]
  exact h

/-- Moving clipped sums converge to the frozen pressure for every twist
sequence, without zero separation. This is the upper-bound half of the
logarithmic Riemann-sum argument. -/
theorem pressureTaggedMovingCutoffSum_tendsto (w : LiquidHoneycombWeights)
    (τ₁ τ₂ : ℕ → ℝ) (hτ₁ : ∀ n, τ₁ n ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ n, τ₂ n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n)
      (((n + 3 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)))) atTop (𝓝 (freeDimerPressure w)) := by
  let x := fun n : ℕ => ((n + 3 : ℕ) : ℝ)
  let δ := fun n : ℕ => x n ^ (-(3 / 4 : ℝ))
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hx1 (n : ℕ) : 1 ≤ x n := by dsimp [x]; norm_cast; omega
  have hδ (n : ℕ) : 0 < δ n ∧ δ n ≤ 1 :=
    ⟨Real.rpow_pos_of_pos (hx n) _, Real.rpow_le_one_of_one_le_of_nonpos (hx1 n) (by norm_num)⟩
  have hxlim : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp hxlim
  have hquarter : Tendsto (fun n => x n ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hxlim
  let K := 4 * Real.pi * (w.b + w.c)
  have hinv (n : ℕ) : K / (x n * δ n) = K * x n ^ (-(1 / 4 : ℝ)) := by
    have he : x n * δ n = x n ^ (1 / 4 : ℝ) := by
      calc
        _ = x n ^ (1 : ℝ) * x n ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = x n ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add (hx n) _ _).symm
        _ = _ := by norm_num
    rw [he, Real.rpow_neg (hx n).le, div_eq_mul_inv]
  have herr (n : ℕ) :
      |pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n) (δ n) - pressureCutoffIntegral w (δ n)| ≤
        K * x n ^ (-(1 / 4 : ℝ)) := by
    have h := pressureCutoffLog_quadrature_error w (n + 3) (by omega)
      (δ n) (hδ n).1 (τ₁ n) (τ₂ n) (hτ₁ n) (hτ₂ n)
    change |pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n) (δ n) -
      pressureCutoffIntegral w (δ n)| ≤ K / (x n * δ n) at h
    rwa [hinv] at h
  have hdiff : Tendsto (fun n => pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n) (δ n) -
      pressureCutoffIntegral w (δ n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa only [mul_zero] using hquarter.const_mul K)
    intro n
    simpa only [Real.norm_eq_abs] using herr n
  simpa only [sub_add_cancel, zero_add] using
    hdiff.add (pressureCutoffIntegral_tendsto_of_threshold w δ hδ hδlim)

/-- Every sequence of twists has determinant norm at most
exp(m^2(P+ε)) eventually. In particular a zero determinant causes no problem. -/
theorem squareTorusTwistedDet_eventually_le_pressure
    (w : LiquidHoneycombWeights) (τ₁ τ₂ : ℕ → ℝ)
    (hτ₁ : ∀ n, τ₁ n ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ n, τ₂ n ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n (τ₁ n)) (pressureTaggedTwist n (τ₂ n)))‖ ≤
      Real.exp ((((n + 3 : ℕ) : ℝ) ^ 2) * (freeDimerPressure w + ε)) := by
  have hlim := pressureTaggedMovingCutoffSum_tendsto w τ₁ τ₂ hτ₁ hτ₂
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
  apply (squareTorusTwistedDet_norm_le_exp_taggedCutoffSum n w (τ₁ n) (τ₂ n)
    (((n + 3 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) (Real.rpow_pos_of_pos (by positivity) _)).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hn.le (sq_nonneg _)

end TiltedIsing.Impl.Dimers
