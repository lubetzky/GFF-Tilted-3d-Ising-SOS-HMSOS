-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import Mathlib.Tactic

/-! # Taylor summation on a running shell at fixed source support -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Absolute Taylor summation of the signed running rows, with the
scale factor and the tuple diameter retained. The same coefficient
identity can be used for a sharper majorant for a pair of sources.
The analytic disc can be chosen from the same constants at every shell
(Lemma 5.33 [`lem:source-shell-summability`]; the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem sourceRGSourceOnlyScaleTerm_taylor_of_runningRowBounds
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (E : Finset CoefficientRgEdge)
    {C c R : ℝ} (hC : 0 < C) (hc : 0 ≤ c) (hR : 0 < R)
    (hPacking : C * (E.card : ℝ) * R ≤ 1 / 2) :
    let δ := coefficientRgFirstStepSourceField w D.shell.p (F := E)
    let f (u : SourceRGRunningVacuumIndex) (A : CoefficientRgFiniteSource E) :=
      sourceRGRunningVacuumTerm D g H V δ j A u
    let t {m : ℕ} (e : Fin m → E) :=
      c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e))
    (∀ n α x, AnalyticOnNhd ℂ
      (fun A => sourceRGSourceFieldDifference D g H V δ j A n α x) (Metric.ball 0 R)) →
    (∀ {m : ℕ} (_rootMark : Fin m) (e : Fin m → E),
      let row u := Real.exp (t e) * ‖coefficientRgSourceTaylorReadout (f u) e‖
      Summable row ∧ ∑' u, row u ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4)) →
    let S := sourceRGSourceOnlyScaleTerm D g H V δ j
    (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) S p 0 (ENNReal.ofReal R)) ∧
    (∀ (m : ℕ) (e : Fin m → E), coefficientRgSourceTaylorReadout S e =
      ∑' u, coefficientRgSourceTaylorReadout (f u) e) ∧
    ∀ (m : ℕ) (e : Fin m → E), ‖coefficientRgSourceTaylorReadout S e‖ ≤
      C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * Real.exp (-t e) := by
  classical
  intro δ f t hAnalytic hRows S
  have hzero (u : SourceRGRunningVacuumIndex) : f u 0 = 0 := by
    rcases u with ⟨r, d, M, z⟩
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp M.property).2
    dsimp only [f, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, jetKernelOneStepInputProduct]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [sourceRGRawMaskedInput, hi, sourceRGSourceFieldDifference_zero D g H V δ
        (coefficientRgFirstStepSourceField_zero w D.shell.p E)]
  have hRow (u : SourceRGRunningVacuumIndex) : AnalyticOnNhd ℂ (f u) (Metric.ball 0 R) := by
    intro a ha
    rcases u with ⟨r, d, M, z⟩
    simp only [f, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, jetKernelOneStepInputProduct]
    refine analyticAt_const.fun_mul (analyticAt_const.fun_mul (AnalyticAt.fun_mul ?_ analyticAt_const))
    apply Finset.analyticAt_fun_prod
    intro i _
    simp only [sourceRGRawMaskedInput]
    split_ifs
    · exact hAnalytic _ _ _ a ha
    · exact analyticAt_const
    · exact analyticAt_const
  have hq : (2 : ℝ) ^ (-(3 : ℝ) * j / 4) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have hMass (m : ℕ) (e : Fin m → E) :
      let row u := ‖coefficientRgSourceTaylorReadout (f u) e‖
      Summable row ∧ ∑' u, row u ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * Real.exp (-t e) := by
    intro row
    cases m with
    | zero =>
      have hr : row = (fun _ : SourceRGRunningVacuumIndex => (0 : ℝ)) := by
        funext u
        simp [row, coefficientRgSourceTaylorReadout, iteratedFDeriv_zero_apply, hzero]
      rw [hr]
      exact ⟨summable_zero, by simp only [tsum_zero]; positivity⟩
    | succ m =>
      have h := hRows (⟨0, Nat.succ_pos _⟩ : Fin (m + 1)) e
      have hs : Summable row := by
        simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] using
          h.1.mul_left (Real.exp (-(t e)))
      refine ⟨hs, ?_⟩
      have he : Real.exp (t e) * ∑' u, row u ≤ C ^ (m + 1) * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := by
        rw [← tsum_mul_left]
        exact h.2
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_comm _ _).trans_le he)
  have hCoeff (m : ℕ) (e : Fin m → E) :
      (Summable fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) ∧
        (∑' u, ‖coefficientRgSourceTaylorReadout (f u) e‖) ≤ C ^ m := by
    have ht : 0 ≤ t e := mul_nonneg hc (Real.sqrt_nonneg _)
    have he : Real.exp (-t e) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    refine ⟨(hMass m e).1, (hMass m e).2.trans ?_⟩
    calc
      _ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * 1 :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ C ^ m := by rw [mul_one]; exact mul_le_of_le_one_right (pow_nonneg hC.le _) hq
  obtain ⟨hp, hSum⟩ := sourceRGSourceOnlyScaleTerm_hasPowerSeries_of_basisMajorant D g H V δ j
    hR hC.le hPacking hRow hCoeff
  refine ⟨hp, hSum, fun m e => ?_⟩
  rw [show coefficientRgSourceTaylorReadout S e = _ from hSum m e]
  exact (norm_tsum_le_tsum_norm (hMass m e).1).trans (hMass m e).2

end TiltedIsing.Impl.RG

end
