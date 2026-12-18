-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Tactic

/-! # Positive-word activity at the correction scale -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped ENNReal NNReal

/-- At each anchor, the positive-order part of the outer seed is linear
in the source radius down to radius zero. The unmarked endpoint is
estimated separately by the matched compensated kernel bound. -/
theorem positiveSeedMass_le_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : Pos) {ρ R : ℝ≥0} (hR : 0 < R) (hρ : ρ ≤ R)
    (root : FieldOccurrence) :
    (∑' S : Finset FieldOccurrence, ∑' m : FirstBulkSourceMultiIndex,
      if m ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
        (‖w S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) ≤
      ENNReal.ofReal ((ρ : ℝ) / R) * firstBulkSourceMarkedNorm w a c R := by
  classical
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hρ' : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  unfold firstBulkSourceMarkedNorm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup _ root) bot_le)
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun m => ?_
  by_cases hm : m ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport S m
  · rw [ite_eq_left hm, ite_eq_left hm.2]
    have hd := firstBulkSourceDegree_pos hm.1
    have hp : (ρ : ℝ) ^ firstBulkSourceDegree m ≤
        ((ρ : ℝ) / R) * (R : ℝ) ^ firstBulkSourceDegree m := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp only [hk, pow_succ]
      calc
        _ ≤ (R : ℝ) ^ k * (ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg ρ) hρ' k)
            (NNReal.coe_nonneg ρ)
        _ = _ := by field_simp
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (ρ : ℝ) / R)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖w S m‖ * c.val ^ S.card * (((ρ : ℝ) / R) * (R : ℝ) ^ firstBulkSourceDegree m) *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by positivity [c.property])) (Real.exp_nonneg _)
      _ = _ := by ring
  · rw [ite_eq_right hm]
    exact bot_le

end TiltedIsing.Impl.RG.P188
