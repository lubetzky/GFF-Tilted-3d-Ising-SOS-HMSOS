-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportUVResponse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGramReserve
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal NNReal

local instance partitionRunningResponseFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Build the selected trajectory's bulk response at the UV and running
Taylor radius. The radius depends on the support and the chosen bounds,
with the shell-zero scale fixed by the selection. -/
theorem s8Stopped_runningResponse_of_wordBudget_and_uvCorrection
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β) (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    (σ : NNReal) (hσ : 0 < σ) {budget : ℝ≥0∞} (hBudget : budget < ⊤)
    (C : JetFlowConstants) {Cp R B Cuv : ℝ} (hCp : 0 ≤ Cp)
    (hR : 0 < R) (hB : 0 ≤ B) (hCuv : 0 < Cuv)
    (radius : Finset CoefficientRgEdge → NNReal) (hradius : ∀ E, 0 < radius E) :
    let T := p.toNativeTrajectory hm critical
    let s := infraredScale T.native.shell
    let U j := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let K := 4 * max 1 (Cp / C.cΓ) * max 1 (4 * (S.s.val / 2 * B)) * R⁻¹
    let K' := max K (max 1 budget.toReal * (σ : ℝ)⁻¹ + Cuv)
    let r E := min (min (σ : ℝ) (1 / (2 * Cuv * ((E.card : ℝ) + 1))))
      (min (radius E : ℝ) (1 / (2 * K * ((E.card : ℝ) + 1))))
    firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ budget →
    (∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ Cuv ^ m) →
    (∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ (s j) C.c₁ C.cΓ) →
    (∀ j l b, ‖(sourceRGPairing T.native T.shells j).value l b‖ *
      jetKernelOneStepLineWeight C.κ (s j) (l.2 - b.2) ≤
        Cp * (s j) ^ (1 + (l.1.2.order + b.1.2.order))) →
    (∀ j, (U j).FiniteAt C.κ C.ρ (s j) ∧
      (C.c₁ / C.cΓ) * ((U j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4) →
    (∀ j, (∀ E n a x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j Y n a x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ)^j * B) →
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = min (r E) (1 / (2 * K' * ((E.card : ℝ) + 1))) / 2 ∧
      Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ ∧
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * Φ.smallerRadius →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
          ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X := by
  intro T s U K K' r hMarked hCorr hShell hPoint hOrd hRun E
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hDegree : 16 * Real.sqrt C.cΓ ≤ C.ρ := by
    have ht : 5 * Real.sqrt C.cΓ / C.ρ ≤ 1 / 4 := by
      simpa only [mul_div_assoc, ← mul_assoc, show (4 : ℝ) * (5 / 4) = 5 by norm_num]
        using C.windingGramReserve
    linarith [(div_le_iff₀ hρ).mp ht, Real.sqrt_nonneg C.cΓ]
  have hsv : infraredScale T.native.shell 0 = S.s.val / 2 := T.nativeScale_zero_eq
  have hRadUV : 0 < min (σ : ℝ) (1 / (2 * Cuv * ((E.card : ℝ) + 1))) :=
    lt_min (by exact_mod_cast hσ) (by positivity)
  obtain ⟨hKU, _, hRadShell, hShellSeries, _, hShellBound⟩ :=
    T.shellSource_series_and_pointwise_of_runningWordBudget σ hσ (hMarked.trans_lt hBudget)
      C.κ_pos hρ hCp hShell hPoint hDegree hR hB
      (by norm_num : (0 : ℝ) ≤ 7 / 6) Packet8NativeTrajectoryAt.nativeFixedMarkGrowth_le radius hradius hOrd
      (fun j => (hRun j).1) (fun j => (hRun j).2)
  rw [hsv] at hKU hRadShell hShellSeries hShellBound
  have hK : 0 < K := hKU
  have hK' : 0 < K' := hK.trans_le (le_max_left ..)
  have hr : 0 < r E := lt_min hRadUV (hRadShell E)
  obtain ⟨hUVSeries, hUVBound⟩ :=
    T.uvSource_series_and_tupleBound_of_markedBudget_and_correction σ hσ hBudget hMarked hCuv hCorr
  have hPositive := ENNReal.ofReal_pos.mpr hr
  have hUV : ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.uvSource (E := E)) q 0 (ENNReal.ofReal (r E)) := by
    obtain ⟨q, hq⟩ := hUVSeries E
    exact ⟨q, hq.mono hPositive (ENNReal.ofReal_le_ofReal (min_le_left ..))⟩
  have hS (j : ℕ) : ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.shellSource (E := E) j) q 0
      (ENNReal.ofReal (r E)) := by
    obtain ⟨q, hq⟩ := hShellSeries j E
    exact ⟨q, hq.mono hPositive (ENNReal.ofReal_le_ofReal (min_le_right ..))⟩
  have hUV' (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖coefficientRgSourceTupleReadout (fun G => T.uvSource (E := G)) e‖ ≤ K' ^ m :=
    (hUVBound m e).trans (pow_le_pow_left₀ (by positivity) (le_max_right ..) _)
  have hS' (j m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖coefficientRgSourceTupleReadout (fun G => T.shellSource (E := G) j) e‖ ≤
        K' ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) :=
    (hShellBound j m e).trans ((mul_exp_neg_sqrt_le (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK.le (le_max_left ..) _) (by positivity)))
  obtain ⟨Φ, hUVEq, hSEq, hLimit, hRadius, hTail⟩ :=
    T.sourceFunctional_of_nativeTaylorBounds E hr hK' hUV hS hUV' hS'
  obtain ⟨q, hq⟩ := hUV
  refine ⟨Φ, hUVEq, hSEq, hLimit, hRadius, hTail, fun X hX => ?_⟩
  have hDisc : ‖X‖ < min (r E) (1 / (2 * K' * ((E.card : ℝ) + 1))) := calc
    ‖X‖ < 2 * Φ.smallerRadius := hX
    _ = min (r E) (1 / (2 * K' * ((E.card : ℝ) + 1))) := by rw [hRadius]; ring
  obtain ⟨hUVAnalytic, hUVNorm⟩ := T.uvSource_analyticAt_and_norm_le_of_tupleBound hK' hq hUV' X hDisc
  refine ⟨hUVAnalytic, hUVNorm, fun j => ?_⟩
  obtain ⟨qj, hqj⟩ := hS j
  apply hqj.analyticAt_of_mem
  rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  exact hDisc.trans_le (min_le_left ..)

end TiltedIsing.Impl.RG.Packet3

end
