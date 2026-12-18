-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTailReality
import Mathlib.Tactic

/-! # The decay and limit estimates in physical history coordinates, Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

variable {Eν Ev : Type*} [NormedAddCommGroup Eν] [NormedAddCommGroup Ev]
  [NormedSpace ℝ Eν] [NormedSpace ℝ Ev]

/-- Recover the actual quadratic jets by undoing the history weight. -/
@[expose] noncomputable def criticalHistoryQuadratic
    (x : CriticalTailCoordinates Eν Ev) (j : ℕ) : Eν × Ev :=
  (criticalTailRatio ^ j • x.1 j, criticalTailRatio ^ j • x.2.1 j)

theorem criticalHistoryQuadratic_le
    (x : CriticalTailCoordinates Eν Ev) (j : ℕ) :
    ‖criticalHistoryQuadratic x j‖ ≤ criticalTailRatio ^ j * ‖x‖ := by
  change max ‖criticalTailRatio ^ j • x.1 j‖ ‖criticalTailRatio ^ j • x.2.1 j‖ ≤ _
  rw [max_le_iff, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg criticalTailRatio_pos.le _)]
  exact ⟨mul_le_mul_of_nonneg_left
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j).trans (le_max_left _ _))
    (pow_nonneg criticalTailRatio_pos.le _),
    mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm ENNReal.top_ne_zero x.2.1 j).trans
      ((le_max_left _ _).trans (le_max_right _ _))) (pow_nonneg criticalTailRatio_pos.le _)⟩

theorem criticalHistoryQuadratic_tendsto (x : CriticalTailCoordinates Eν Ev) :
    Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) := by
  apply squeeze_zero_norm (criticalHistoryQuadratic_le x)
  convert (tendsto_pow_atTop_nhds_zero_of_lt_one criticalTailRatio_pos.le
    criticalTailRatio_lt_one).mul_const ‖x‖ using 1
  simp

/-- The weighted bound implies every pointwise estimate of eq. (5.19) [`eq:critical-flow-estimate`].
The source identifies the value of M via the forcing on the flat history. -/
theorem criticalHistory_decay_estimate_of_weighted_bound
    (t : ℝ) (x : CriticalTailCoordinates Eν Ev) {M : ℝ} (hx : ‖x‖ ≤ M) :
    let lam := criticalHistoryQuartic t x.2.2
    let lamLimit := criticalHistoryQuarticLimit t x.2.2
    Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
      Tendsto lam atTop (𝓝 lamLimit) ∧
      (∀ j, ‖criticalHistoryQuadratic x j‖ + |lam (j + 1) - lam j| + |lam j - lamLimit| ≤
        (2 + criticalFlowHistoryDecayConstant) * M * criticalTailRatio ^ j) ∧
      |lamLimit - t| ≤ criticalFlowHistoryDecayConstant * M := by
  have hcr : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hm : ‖x.2.2‖ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  refine ⟨criticalHistoryQuadratic_tendsto x, criticalHistoryQuartic_tendsto t _, ?_, ?_⟩
  · intro j
    rw [criticalHistoryQuartic_step]
    have hj := pow_nonneg criticalTailRatio_pos.le j
    have hq := (criticalHistoryQuadratic_le x j).trans (mul_le_mul_of_nonneg_left hx hj)
    have hinc := (criticalHistoryIncrement_abs_le x.2.2 j).trans
      (mul_le_mul_of_nonneg_left hm hj)
    have htail := (criticalHistoryQuartic_tail_le t x.2.2 j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hcr) hj)
    nlinarith only [hq, hinc, htail]
  · exact (criticalHistoryQuarticLimit_sub_initial_le t _).trans
      (mul_le_mul_of_nonneg_left hm hcr)

end TiltedIsing.Impl.RG
