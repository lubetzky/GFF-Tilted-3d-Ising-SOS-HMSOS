-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Running normalization drift

The normalization estimates in the proof of Lemma 5.20 [`lem:running-curvature`]. All bounds are uniform in the sequence `Z`.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The loss exponent in Lemma 5.20 [`lem:running-curvature`]. -/
@[expose] noncomputable def runningCurvatureEta (ε : ℝ) : ℝ :=
  -Real.log (1 - ε) / Real.log 2

/-- The relative curvature scale before replacing it by its geometric bound
(the proof of Lemma 5.20 [`lem:running-curvature`]). -/
@[expose] noncomputable def runningCurvatureRatio (s₀ ε : ℝ) (k : ℕ) : ℝ :=
  s₀ / (2 * (1 - ε)) ^ k

/-- The quotient condition implies a positive normalization and the product
lower bound. In particular nonvanishing need not be assumed separately.
The convention `0 / 0 = 0` cannot satisfy the small-ratio condition. -/
theorem runningNormalization_lower_bound {ε : ℝ} (hε : ε < 1)
    {Z : ℕ → ℝ} (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, |Z (k + 1) / Z k - 1| ≤ ε) :
    ∀ k, 0 < Z k ∧ (1 - ε) ^ k ≤ Z k := by
  intro k
  induction k with
  | zero => simp [hZ₀]
  | succ k ih =>
    have hr : 1 - ε ≤ Z (k + 1) / Z k := by
      have := (abs_le.mp (hZ k)).1
      linarith
    have hstep : (1 - ε) * Z k ≤ Z (k + 1) :=
      (le_div_iff₀ ih.1).mp hr
    have hp : 0 < (1 - ε) * Z k := mul_pos (by linarith) ih.1
    refine ⟨hp.trans_le hstep, ?_⟩
    calc
      (1 - ε) ^ (k + 1) = (1 - ε) * (1 - ε) ^ k := by ring
      _ ≤ (1 - ε) * Z k := mul_le_mul_of_nonneg_left ih.2 (by linarith)
      _ ≤ Z (k + 1) := hstep

/-- A matching upper product estimate, useful when comparing histories. -/
theorem runningNormalization_upper_bound {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1)
    {Z : ℕ → ℝ} (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, |Z (k + 1) / Z k - 1| ≤ ε) :
    ∀ k, Z k ≤ (1 + ε) ^ k := by
  intro k
  induction k with
  | zero => simp [hZ₀]
  | succ k ih =>
    have hp := (runningNormalization_lower_bound hε hZ₀ hZ k).1
    have hr : Z (k + 1) / Z k ≤ 1 + ε := by
      have := (abs_le.mp (hZ k)).2
      linarith
    calc
      Z (k + 1) ≤ (1 + ε) * Z k := (div_le_iff₀ hp).mp hr
      _ ≤ (1 + ε) * (1 + ε) ^ k := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 + ε) ^ (k + 1) := by ring

/-- History-uniform relative curvature control on the dyadic shell. -/
theorem runningCurvatureRatio_bound {ε s₀ : ℝ} (hε : ε < 1) (hs₀ : 0 ≤ s₀)
    {Z : ℕ → ℝ} (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, |Z (k + 1) / Z k - 1| ≤ ε) (k : ℕ) :
    (s₀ / (2 : ℝ) ^ k) / Z k ≤ runningCurvatureRatio s₀ ε k := by
  obtain ⟨hp, hl⟩ := runningNormalization_lower_bound hε hZ₀ hZ k
  rw [div_div, runningCurvatureRatio, mul_pow]
  exact div_le_div_of_nonneg_left hs₀ (by positivity)
    (mul_le_mul_of_nonneg_left hl (by positivity))

/-- The geometric product estimate has exactly the exponent printed in
`eq:running-curvature-gain`, rather than an unspecified decay exponent. -/
theorem runningCurvatureRatio_eq_rpow {ε : ℝ} (hε : ε < 1) (s₀ : ℝ) (k : ℕ) :
    runningCurvatureRatio s₀ ε k =
      s₀ * (2 : ℝ) ^ (-((1 - runningCurvatureEta ε) * (k : ℝ))) := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hpow : (2 : ℝ) ^ (1 - runningCurvatureEta ε) = 2 * (1 - ε) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log 2 * (1 - runningCurvatureEta ε) =
        Real.log 2 + Real.log (1 - ε) := by
      unfold runningCurvatureEta
      field_simp
      ring
    rw [he, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
  rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num),
    Real.rpow_natCast, hpow]
  simp [runningCurvatureRatio, div_eq_mul_inv]

/-- For small normalization losses the relative curvature is uniformly
bounded by its initial size. -/
theorem runningCurvatureRatio_le_initial {ε s₀ : ℝ} (hε : ε ≤ 1 / 2)
    (hs₀ : 0 ≤ s₀) (k : ℕ) : runningCurvatureRatio s₀ ε k ≤ s₀ := by
  have hb : 1 ≤ 2 * (1 - ε) := by linarith
  exact (div_le_self hs₀ (one_le_pow₀ hb)).trans_eq rfl

end TiltedIsing.Impl.RG
