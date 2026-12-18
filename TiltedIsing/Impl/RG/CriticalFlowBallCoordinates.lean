-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowEstimate
import Mathlib.Tactic

/-! # The closed Banach ball in the source history norms, Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

theorem criticalFlowHistoryWeight_mul_ratio (j : ℕ) :
    criticalFlowHistoryWeight j * criticalTailRatio ^ j = 1 := by
  unfold criticalFlowHistoryWeight criticalTailRatio
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← mul_pow]
  rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', one_pow]

theorem criticalFlowHistoryWeight_positive (j : ℕ) : 0 < criticalFlowHistoryWeight j :=
  pow_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) j

variable {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]

/-- For a fixed initial quartic t, the source history ball is exactly
the image of the closed ball of the weighted Banach coordinates. -/
theorem criticalFlowHistory_inBall_iff_coordinates
    (H : CriticalFlowHistory Iν Iv) (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (H.lambda 0 = t ∧ criticalFlowQuadraticHistoryNorm H ≤ ENNReal.ofReal ρ ∧
      criticalFlowQuarticIncrementNorm H ≤ ρ) ↔
    ∃ x : CriticalTailCoordinates (CriticalNuJet Iν) (CriticalVJet Iv), ‖x‖ ≤ ρ ∧
      H.q = criticalHistoryQuadratic x ∧ H.lambda = criticalHistoryQuartic t x.2.2 := by
  constructor
  · rintro ⟨ht, hq, hm⟩
    have hqj (j : ℕ) : criticalFlowHistoryWeight j * ‖H.q j‖ ≤ ρ :=
      (ENNReal.ofReal_le_ofReal_iff hρ).mp
        ((le_iSup (fun k => ENNReal.ofReal
          (criticalFlowHistoryWeight k * criticalFlowQuadraticCoefficientNorm (H.q k))) j).trans hq)
    have hmj (j : ℕ) : criticalFlowHistoryWeight j * |H.lambda (j + 1) - H.lambda j| ≤ ρ :=
      (le_csSup H.lambdaIncrementWeightedBounded ⟨j, rfl⟩).trans hm
    have hν (j : ℕ) : ‖criticalFlowHistoryWeight j • (H.q j).1‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (criticalFlowHistoryWeight_positive j)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (criticalFlowHistoryWeight_positive j).le).trans (hqj j)
    have hv (j : ℕ) : ‖criticalFlowHistoryWeight j • (H.q j).2‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (criticalFlowHistoryWeight_positive j)]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (criticalFlowHistoryWeight_positive j).le).trans (hqj j)
    have hm' (j : ℕ) : ‖criticalFlowHistoryWeight j * (H.lambda (j + 1) - H.lambda j)‖ ≤ ρ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (criticalFlowHistoryWeight_positive j)]
      exact hmj j
    let ν : CriticalBoundedSequence (CriticalNuJet Iν) :=
      ⟨fun j => criticalFlowHistoryWeight j • (H.q j).1,
        memℓp_infty ⟨ρ, by rintro _ ⟨j, rfl⟩; exact hν j⟩⟩
    let v : CriticalBoundedSequence (CriticalVJet Iv) :=
      ⟨fun j => criticalFlowHistoryWeight j • (H.q j).2,
        memℓp_infty ⟨ρ, by rintro _ ⟨j, rfl⟩; exact hv j⟩⟩
    let m : CriticalBoundedSequence ℝ :=
      ⟨fun j => criticalFlowHistoryWeight j * (H.lambda (j + 1) - H.lambda j),
        memℓp_infty ⟨ρ, by rintro _ ⟨j, rfl⟩; exact hm' j⟩⟩
    refine ⟨(ν, v, m), ?_, ?_, ?_⟩
    · exact max_le (lp.norm_le_of_forall_le' _ hν)
        (max_le (lp.norm_le_of_forall_le' _ hv) (lp.norm_le_of_forall_le' _ hm'))
    · funext j
      have he := criticalFlowHistoryWeight_mul_ratio j
      rw [mul_comm] at he
      change H.q j = (criticalTailRatio ^ j • (criticalFlowHistoryWeight j • (H.q j).1),
        criticalTailRatio ^ j • (criticalFlowHistoryWeight j • (H.q j).2))
      rw [smul_smul, smul_smul, he, one_smul, one_smul]
    · funext j
      induction j with
      | zero => exact ht.trans (criticalHistoryQuartic_zero t m).symm
      | succ j ih =>
        have he := criticalFlowHistoryWeight_mul_ratio j
        rw [mul_comm] at he
        have he' := criticalHistoryQuartic_step t m j
        change criticalHistoryQuartic t m (j + 1) - criticalHistoryQuartic t m j =
          criticalTailRatio ^ j * (criticalFlowHistoryWeight j * (H.lambda (j + 1) - H.lambda j)) at he'
        rw [← mul_assoc, he, one_mul, ← ih] at he'
        linarith
  · rintro ⟨x, hx, hq, hm⟩
    refine ⟨by rw [hm, criticalHistoryQuartic_zero], ?_, ?_⟩
    · apply iSup_le
      intro j
      apply ENNReal.ofReal_le_ofReal
      rw [hq]
      calc
        _ ≤ criticalFlowHistoryWeight j * (criticalTailRatio ^ j * ‖x‖) :=
          mul_le_mul_of_nonneg_left (criticalHistoryQuadratic_le x j) (criticalFlowHistoryWeight_positive j).le
        _ = ‖x‖ := by rw [← mul_assoc, criticalFlowHistoryWeight_mul_ratio, one_mul]
        _ ≤ ρ := hx
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨j, rfl⟩
      change criticalFlowHistoryWeight j * |H.lambda (j + 1) - H.lambda j| ≤ ρ
      rw [hm, criticalHistoryQuartic_step]
      calc
        _ ≤ criticalFlowHistoryWeight j * (criticalTailRatio ^ j * ‖x.2.2‖) :=
          mul_le_mul_of_nonneg_left (criticalHistoryIncrement_abs_le x.2.2 j)
            (criticalFlowHistoryWeight_positive j).le
        _ = ‖x.2.2‖ := by rw [← mul_assoc, criticalFlowHistoryWeight_mul_ratio, one_mul]
        _ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hx

end TiltedIsing.Impl.RG
