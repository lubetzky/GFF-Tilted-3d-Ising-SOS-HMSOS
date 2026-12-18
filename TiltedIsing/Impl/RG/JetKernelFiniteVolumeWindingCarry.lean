-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import Mathlib.Tactic

/-! # Engineering transport of finite-volume winding errors

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A finite-volume difference can have nonzero relevant
and marginal jets. Its unchanged coefficient row is carried at the
ordinary engineering cost when the scale is halved.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- An arbitrary positive-degree quotient row pays at most one power of
two under engineering transport to the next scale. The weight decreases
with scale, and every derivative factor decreases too. This bound uses
no vanishing Taylor coefficients. -/
theorem finiteVolumeJetRowNorm_half_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ K κ ρ (s / 2) ≤ 2 * finiteVolumeJetRowNorm Γ K κ ρ s := by
  unfold finiteVolumeJetRowNorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hdegree : ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) ≤
      2 * ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    let r : ℝ := (n + 2 : ℝ) / 2 - 2
    change ρ ^ (n + 2) * (s / 2) ^ r ≤ 2 * (ρ ^ (n + 2) * s ^ r)
    have hr : r ≥ -1 := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (1 / 2 : ℝ) ^ r ≤ 2 := by
      calc
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr
        _ = _ := by norm_num
    rw [show s / 2 = (1 / 2 : ℝ) * s by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.le,
      mul_left_comm (ρ ^ (n + 2))]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  rw [← mul_assoc (2 : ℝ≥0∞)]
  apply mul_le_mul' hdegree
  apply mul_le_mul' le_rfl
  apply ENNReal.tsum_le_tsum
  intro a
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg _)
  · positivity
  · positivity

end TiltedIsing.Impl.RG
