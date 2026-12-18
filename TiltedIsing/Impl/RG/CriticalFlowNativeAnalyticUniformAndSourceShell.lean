-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet
public import TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticUniform
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerEstimate
public import TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticResponse
import all TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticResponse
import all TiltedIsing.Impl.RG.CriticalFlowNativeRunningWickBound
import Mathlib.Tactic

/-! # Uniform analytic assembly across coefficient families -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Lozenge Topology Transfer
open scoped ENNReal

/-- The numerical response constant depends only on the common decay
rate and the Taylor bound. It is chosen before the admissible family,
temperature, slope, weight and native trajectory. The UV and each
shell term remain the native functions (Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem analyticResponse_uniform_of_nativeTaylorAndSourceShell
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (r : Finset CoefficientRgEdge → ℝ)
    (hr : ∀ E, 0 < r E) :
    ∃ Cr > 0,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
      let U (E : Finset CoefficientRgEdge) := T.uvSource (E := E)
      let G (j : ℕ) (E : Finset CoefficientRgEdge) := T.shellSource (E := E) j
      let s := infraredScale T.native.shell
      let uv (m : ℕ) (e : Fin m → CoefficientRgEdge) := coefficientRgSourceTupleReadout U e
      let shell (j m : ℕ) (e : Fin m → CoefficientRgEdge) :=
        coefficientRgSourceTupleReadout (G j) e
      (∀ E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (U E) p 0 (ENNReal.ofReal (r E))) →
      (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j E) p 0 (ENNReal.ofReal (r E))) →
      (∀ m e, ‖uv m e‖ ≤ C ^ m * Real.exp (-c * Real.sqrt (s 0 * coefficientRgEdgeTupleDiameter e))) →
      (∀ j m e, ‖shell j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e))) →
      (∀ j (e : Fin 2 → CoefficientRgEdge), ‖shell j 2 e‖ ≤ C ^ 2 *
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
          ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
          Real.exp (-c * Real.sqrt (s k * coefficientRgEdgeTupleDiameter e))) →
      (∀ m (e : Fin m → CoefficientRgEdge) (a : HexCoord),
        let e' := fun i => ((e i).1 + a, (e i).2)
        uv m e' = uv m e ∧ ∀ j, shell j m e' = shell j m e) →
      ∃ B : HmsosCanonicalAnalyticBulkResponse,
        B.C = Cr ∧ B.s₀ = s 0 ∧
        (∀ E, (B.sourceFunctional E).radius = min (r E) (1 / (2 * C * ((E.card : ℝ) + 1)))) ∧
        (∀ E, (B.sourceFunctional E).ultraviolet = U E) ∧
        (∀ E j, (B.sourceFunctional E).scaleTerm j = G j E) ∧
        T.SourceShellSummabilityByEdgeSet := by
  classical
  obtain ⟨Cr, hCr, hResponse⟩ := analyticResponse_uniform_of_nativeTaylor hC hc r hr
  refine ⟨Cr, hCr, ?_⟩
  intro F β x y hb hx w d T U G s uv shell hU hG hUv hShell hTwo hTrans
  obtain ⟨B, hBC, hBs, hRad, hTermsUV, hTermsShell⟩ :=
    hResponse T hU hG hUv hShell hTwo hTrans
  refine ⟨B, hBC, hBs, hRad, hTermsUV, hTermsShell, ?_⟩
  choose Pu hPu using hU
  choose Pg hPg using hG
  have expanded (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (ha : ‖A‖ < r E) :
      (∀ j, HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => shell j m (Subtype.val ∘ e)) A)
        (G j E A)) ∧ HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => uv m (Subtype.val ∘ e)) A) (U E A) := by
    have hball : A ∈ Metric.eball 0 (ENNReal.ofReal (r E)) := by
      rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    constructor
    · intro j
      simpa only [show ∀ m (e : Fin m → E),
        shell j m (Subtype.val ∘ e) = coefficientRgSourceTaylorReadout (G j E) e from
        fun _ => nativeReadout_on_support (G j) (hPg j E) (fun h => fun A' => T.shellSource_extend h A' j)]
        using coefficientRgSourceTaylor_hasSum_of_powerSeries (hPg j E) hball
    · simpa only [show ∀ m (e : Fin m → E),
        uv m (Subtype.val ∘ e) = coefficientRgSourceTaylorReadout (U E) e from
        fun _ => nativeReadout_on_support U (hPu E) T.uvSource_extend]
        using coefficientRgSourceTaylor_hasSum_of_powerSeries (hPu E) hball
  obtain ⟨K, hK, hShellPair, hUVPair⟩ :=
    coefficientRgTwoSourceShellBounds_of_mergerEstimate T.native.shell
      (fun j => shell j 2) (uv 2) (pow_pos hC 2) hc hTwo (hUv 2)
  have exp_mono (X : ℝ) : Real.exp (-c * Real.sqrt X) ≤ Real.exp (-(c / 2) * Real.sqrt X) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le (Real.sqrt_nonneg X)])
  have hPoly (e : Fin 2 → CoefficientRgEdge) :
      0 ≤ (1 + s 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) := by
    apply Real.rpow_nonneg
    have hs₀ : 0 ≤ s 0 := by simpa [s, infraredScale] using T.native.shell.dStar.property.le
    linarith [mul_nonneg hs₀ (coefficientRgEdgeTupleDiameter_nonneg e)]
  refine ⟨max C K, c / 2, hC.trans_le (le_max_left _ _), half_pos hc, shell, uv,
    fun j _ => tupleReadout_comp_perm_of_analyticAt (G j) (fun E => (hPg j E).analyticAt),
    fun _ => tupleReadout_comp_perm_of_analyticAt U (fun E => (hPu E).analyticAt),
    fun j e => by simp [shell, coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout, T.shellSource_zero, G],
    fun e => by simp [uv, coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout, T.uvSource_zero, U],
    ?_, ?_, ?_, ?_, fun E => ⟨r E, hr E, expanded E⟩⟩
  · intro j m e
    exact (hShell j m e).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le (le_max_left C K) m)
        (Real.rpow_nonneg (by norm_num) _)) (exp_mono _) (Real.exp_pos _).le (by positivity))
  · intro j e
    exact (hShellPair j e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C K)
        (Real.rpow_nonneg (by norm_num) _)) (hPoly e)) (Real.exp_pos _).le)
  · intro m e
    exact (hUv m e).trans
      (mul_le_mul (pow_le_pow_left₀ hC.le (le_max_left C K) m) (exp_mono _)
        (Real.exp_pos _).le (by positivity))
  · intro e
    exact (hUVPair e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C K) (hPoly e))
      (Real.exp_pos _).le)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
