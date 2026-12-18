-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexBetaRealRestriction
public import TiltedIsing.Impl.RG.CriticalFlowBallCoordinates
import Mathlib.Tactic

/-! # Real history directions in the complex domain -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem complexHistoryOfReal_q_norm_le_iff
    (H H' : SourceCriticalHistory) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ‖(coefficientRgComplexHistoryOfReal H).q j -
      (coefficientRgComplexHistoryOfReal H').q j‖ ≤ a ↔ ‖H.q j - H'.q j‖ ≤ a := by
  simp only [coefficientRgComplexHistoryOfReal, Prod.mk_sub_mk, Prod.norm_def, max_le_iff,
    Pi.sub_apply, pi_norm_le_iff_of_nonneg ha, Prod.fst_sub, Prod.snd_sub]
  exact and_congr_right fun _ => ⟨fun h i => h i.1 i.2, fun h w i => h (w, i)⟩

private theorem complexHistoryOfReal_q_norm
    (H H' : SourceCriticalHistory) (j : ℕ) :
    ‖(coefficientRgComplexHistoryOfReal H).q j -
      (coefficientRgComplexHistoryOfReal H').q j‖ = ‖H.q j - H'.q j‖ :=
  le_antisymm ((complexHistoryOfReal_q_norm_le_iff H H' j (norm_nonneg _)).2 le_rfl)
    ((complexHistoryOfReal_q_norm_le_iff H H' j (norm_nonneg _)).1 le_rfl)

/-- The real small-history ball is contained in the complex domain of
the same radius. Currying the slope variables preserves the sup norm
(§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexHistoryOfReal_inDomain_of_small
    {H : SourceCriticalHistory} {e r : ℝ} (hr : 0 ≤ r)
    (hH : SourceCriticalHistorySmall H e r) :
    (coefficientRgComplexHistoryOfReal H).InDomain e := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · let Z : SourceCriticalHistory := ⟨0, 0, ⟨0, by simp⟩⟩
    have hz : (coefficientRgComplexHistoryOfReal Z).q j = 0 := rfl
    have hq := complexHistoryOfReal_q_norm H Z j
    rw [hz, sub_zero] at hq
    change ‖(coefficientRgComplexHistoryOfReal H).q j‖ = ‖H.q j - 0‖ at hq
    rw [hq, sub_zero]
    exact ((ENNReal.ofReal_le_ofReal_iff hr).1
      ((le_iSup (fun k => ENNReal.ofReal (criticalFlowHistoryWeight k *
        criticalFlowQuadraticCoefficientNorm (H.q k))) j).trans hH.2.1)).trans hH.2.2.2
  · simpa only [coefficientRgComplexHistoryOfReal, Complex.norm_real, Real.norm_eq_abs]
      using hH.1 j

private theorem criticalHistoryDistance_le_of_small {H H' : SourceCriticalHistory}
    {e r : ℝ} (hr : 0 ≤ r)
    (hH : SourceCriticalHistorySmall H e r) (hH' : SourceCriticalHistorySmall H' e r) :
    sourceCriticalHistoryDistance H H' ≤ ENNReal.ofReal (2 * r) := by
  have hweight (j : ℕ) := (criticalFlowHistoryWeight_positive j).le
  have hq (G : SourceCriticalHistory) (hG : SourceCriticalHistorySmall G e r) (j : ℕ) :
      criticalFlowHistoryWeight j * ‖G.q j‖ ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hr).1
      ((le_iSup (fun k => ENNReal.ofReal (criticalFlowHistoryWeight k *
        criticalFlowQuadraticCoefficientNorm (G.q k))) j).trans hG.2.1)
  have hinc (G : SourceCriticalHistory) (hG : SourceCriticalHistorySmall G e r) (j : ℕ) :
      criticalFlowHistoryWeight j * |G.lambda (j + 1) - G.lambda j| ≤ r :=
    (le_csSup G.lambdaIncrementWeightedBounded ⟨j, rfl⟩).trans hG.2.2.1
  apply iSup_le
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [mul_max_of_nonneg _ _ (hweight j), max_le_iff]
  constructor
  · calc
      _ ≤ criticalFlowHistoryWeight j * (‖H.q j‖ + ‖H'.q j‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hweight j)
      _ ≤ 2 * r := by rw [mul_add]; linarith [hq H hH j, hq H' hH' j]
  · calc
      _ ≤ criticalFlowHistoryWeight j *
          (|H.lambda (j + 1) - H.lambda j| + |H'.lambda (j + 1) - H'.lambda j|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (hweight j)
      _ ≤ 2 * r := by rw [mul_add]; linarith [hinc H hH j, hinc H' hH' j]

/-- For real histories in one small ball with common initial quartic,
the complex direction has quadratic size at most the real history
distance and quartic sup size at most its geometric-series multiple.
The distance is finite on that ball (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexHistoryOfReal_direction_of_small
    {H H' : SourceCriticalHistory} {e r : ℝ} (hr : 0 ≤ r)
    (hH : SourceCriticalHistorySmall H e r) (hH' : SourceCriticalHistorySmall H' e r)
    (h₀ : H.lambda 0 = H'.lambda 0) :
    let d := sourceCriticalHistoryDistance H H'
    let Q := coefficientRgComplexHistoryOfReal H
    let Q' := coefficientRgComplexHistoryOfReal H'
    d < ⊤ ∧
      (∀ j, criticalFlowHistoryWeight j * ‖Q'.q j - Q.q j‖ ≤ d.toReal) ∧
      ∀ j, ‖Q'.lambda j - Q.lambda j‖ ≤ criticalFlowHistoryDecayConstant * d.toReal := by
  intro d Q Q'
  have hd : d < ⊤ := (criticalHistoryDistance_le_of_small hr hH hH').trans_lt ENNReal.ofReal_lt_top
  have hmax (j : ℕ) : criticalFlowHistoryWeight j *
      max ‖H.q j - H'.q j‖
        |(H.lambda (j + 1) - H.lambda j) - (H'.lambda (j + 1) - H'.lambda j)| ≤ d.toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    rw [ENNReal.ofReal_toReal hd.ne]
    exact le_iSup (fun k => ENNReal.ofReal (criticalFlowHistoryWeight k *
      max ‖H.q k - H'.q k‖
        |(H.lambda (k + 1) - H.lambda k) - (H'.lambda (k + 1) - H'.lambda k)|)) j
  have hinc (j : ℕ) :
      |(H'.lambda (j + 1) - H.lambda (j + 1)) - (H'.lambda j - H.lambda j)| ≤
        criticalTailRatio ^ j * d.toReal := by
    rw [show (H'.lambda (j + 1) - H.lambda (j + 1)) - (H'.lambda j - H.lambda j) =
      -((H.lambda (j + 1) - H.lambda j) - (H'.lambda (j + 1) - H'.lambda j)) by ring,
      abs_neg]
    calc
      _ = criticalTailRatio ^ j * (criticalFlowHistoryWeight j * _) := by
        rw [← mul_assoc, mul_comm (criticalTailRatio ^ j), criticalFlowHistoryWeight_mul_ratio, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_max_right _ _)
          (criticalFlowHistoryWeight_positive j).le).trans (hmax j))
        (pow_nonneg criticalTailRatio_pos.le _)
  refine ⟨hd, fun j => ?_, fun j => ?_⟩
  · change criticalFlowHistoryWeight j *
      ‖(coefficientRgComplexHistoryOfReal H').q j - (coefficientRgComplexHistoryOfReal H).q j‖ ≤ _
    rw [complexHistoryOfReal_q_norm, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (criticalFlowHistoryWeight_positive j).le).trans (hmax j)
  · have hsum (n : ℕ) : |H'.lambda n - H.lambda n| ≤
        (∑ k ∈ Finset.range n, criticalTailRatio ^ k) * d.toReal := by
      induction n with
      | zero => simp [h₀]
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul]
        rw [show H'.lambda (n + 1) - H.lambda (n + 1) =
          (H'.lambda n - H.lambda n) +
            ((H'.lambda (n + 1) - H.lambda (n + 1)) - (H'.lambda n - H.lambda n)) by ring]
        exact (abs_add_le _ _).trans (add_le_add ih (hinc n))
    change ‖((H'.lambda j : ℝ) : ℂ) - ((H.lambda j : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hsum j).trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    change (∑ k ∈ Finset.range j, criticalTailRatio ^ k) ≤ (1 - criticalTailRatio)⁻¹
    rw [← tsum_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one]
    exact (summable_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one).sum_le_tsum
      _ (fun k _ => pow_nonneg criticalTailRatio_pos.le k)

end TiltedIsing.Impl.RG
