-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import all TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorSymmetry
import Mathlib.Tactic

/-! # Pointwise Taylor estimate for the compensated native UV term -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Filter Topology
open scoped ENNReal NNReal

local instance packetFiveUVPointwiseFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The Taylor readout of the full compensated UV term retains the source
diameter from both the first step and the fixed-scale connected correction.
The two constants in the exponent may be reduced to their common minimum
(bulk-source functional). -/
theorem uvSource_tuple_le_of_spatialCorrectionBound
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : ℝ≥0) (hσ : 0 < σ)
    {B C a s : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hs : 0 < s)
    (haUV : a ≤ T.spatialWeight.val / Real.sqrt s)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ ENNReal.ofReal B)
    (hBound : ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ C ^ m * Real.exp (-a * Real.sqrt (s * coefficientRgEdgeTupleDiameter e))) :
    ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e‖ ≤
        (max 1 B * (σ : ℝ)⁻¹ + C) ^ m *
          Real.exp (-a * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) := by
  classical
  intro m e
  by_cases hm : m = 0
  · subst m
    simp [coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout, T.uvSource_zero,
      coefficientRgEdgeTupleDiameter]
  let E := coefficientRgSourceTupleSupport e
  let u (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  let W := uvCorrectionCoefficient T
  let S (A : CoefficientRgFiniteSource E) :=
    ∑' j, coefficientRgSourceTaylorSum j (fun f => W j (Subtype.val ∘ f)) A
  let U := coefficientRgFirstStepUltravioletSource T.bulk E
  have hW (j : ℕ) (f : Fin j → CoefficientRgEdge) : ‖W j f‖ ≤ C ^ j := by
    cases j with
    | zero => simp [W, uvCorrectionCoefficient]
    | succ j =>
      exact (hBound (Nat.succ_pos j) f).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Real.sqrt_nonneg _))))
  obtain ⟨hp, hTaylor⟩ := coefficientRgSource_hasPowerSeries_of_orderedBound E W hC hW
  let r := 1 / (2 * C * ((E.card : ℝ) + 1))
  have hr : 0 < r := by unfold r; positivity
  have hGerm : T.uvSource (E := E) =ᶠ[𝓝 0] fun A => U A + S A := by
    filter_upwards [Metric.eball_mem_nhds (0 : CoefficientRgFiniteSource E)
      (ENNReal.ofReal_pos.mpr hr)] with A hA
    have hAll : HasSum (fun j => coefficientRgSourceTaylorSum j
        (fun f => W j (Subtype.val ∘ f)) A) (S A) := by
      simpa only [coefficientRgSourceTaylorMultilinear_apply_const, zero_add] using hp.hasSum hA
    have hShift := hAll.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, show coefficientRgSourceTaylorSum 0
      (fun f : Fin 0 → E => W 0 (Subtype.val ∘ f)) A = 0 by
        simp [coefficientRgSourceTaylorSum, W, uvCorrectionCoefficient], zero_add] at hShift
    change T.uvSource A = U A + S A
    unfold uvSource
    dsimp only
    exact congrArg (_ + ·) hShift
  obtain ⟨pU, hpU⟩ := coefficientRgUltraviolet_hasPowerSeries_of_markedNorm T.bulk
    T.spatialWeight T.fieldWeight σ hσ (hMarked.trans_lt ENNReal.ofReal_lt_top) E
  have hAdd : coefficientRgSourceTaylorReadout (T.uvSource (E := E)) u =
      coefficientRgSourceTaylorReadout U u + coefficientRgSourceTaylorReadout S u := by
    unfold coefficientRgSourceTaylorReadout
    rw [((hGerm.iteratedFDeriv ℂ m).eq_of_nhds), fun_iteratedFDeriv_add_apply (f := U) (g := S)
      hpU.analyticAt.contDiffAt hp.analyticAt.contDiffAt,
      add_apply, mul_add]
  let R := Real.sqrt (s * coefficientRgEdgeTupleDiameter e)
  have hExp : 0 < Real.exp (-a * R) := Real.exp_pos _
  have hFirst : ‖coefficientRgSourceTaylorReadout U u‖ ≤ (max 1 B * (σ : ℝ)⁻¹) ^ m *
      Real.exp (-a * R) := by
    have h := coefficientRgUltraviolet_tuple_scaled_le_of_markedNorm T.bulk
      T.spatialWeight T.fieldWeight σ hσ hMarked hs e
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg haUV) (Real.sqrt_nonneg _))) (by positivity))
  have hCorr : ‖coefficientRgSourceTaylorReadout S u‖ ≤ C ^ m * Real.exp (-a * R) := by
    refine hTaylor m u _ fun π => ?_
    change ‖W m (e ∘ π)‖ ≤ C ^ m * Real.exp (-a * R)
    have h : ‖W m (e ∘ π)‖ ≤ C ^ m *
        Real.exp (-a * Real.sqrt (s * coefficientRgEdgeTupleDiameter (e ∘ π))) := by
      cases m with
      | zero => exact (hm rfl).elim
      | succ j => exact hBound (Nat.succ_pos j) _
    simpa only [R, coefficientRgEdgeTupleDiameter_comp] using h
  change ‖coefficientRgSourceTaylorReadout (T.uvSource (E := E)) u‖ ≤ _
  rw [hAdd]
  refine (norm_add_le _ _).trans ((add_le_add hFirst hCorr).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hExp.le
  exact pow_add_pow_le (by positivity) hC.le hm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
