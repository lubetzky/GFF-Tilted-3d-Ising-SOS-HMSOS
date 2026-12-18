-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRunningResponse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedUVCorrection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RunningBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSourcedPrefixCaps
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningOrdinary
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped ENNReal NNReal Topology

local instance partitionRunningDiscWickFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Choose the running word radius before the receiver and use that radius
for the labelled series and the native bulk response. Keep the ordinary
Wick budget at the same degree and enough disc reserve for the diagonal comparison. -/
theorem s8Stopped_runningDisc_and_response_and_wick_of_selectedMarkedRadius
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hMarkedRadius : S8SelectedPositiveMarkedRadius S)
    (C : JetFlowConstants) (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    {Cp U₀ B₀ : ℝ} (hCp : 0 < Cp) (hB₀ : 0 < B₀)
    (hSmall : (C.c₁ / C.cΓ) / 2 * (U₀ + (Cp / C.c₁ * (S.s.val / 2)) * B₀) ≤ 1 / 160) :
    ∃ (R : ℝ) (radius : Finset CoefficientRgEdge → NNReal) (r : Finset CoefficientRgEdge → ℝ),
      0 < R ∧ (∀ E, 0 < radius E) ∧ (∀ E, (radius E : ℝ) = R / (2 * ((E.card : ℝ) + 1))) ∧
      (∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R / 2) ∧
      (∀ E, 0 < r E) ∧
    ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ} (p : S8SelectorPoint S N β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let s := infraredScale T.native.shell
    let U j := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    (∀ j, |T.normalization.z j| ≤ 1 / 100) →
    (∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ (s j) C.c₁ C.cΓ) →
    (∀ j l b, ‖(sourceRGPairing T.native T.shells j).value l b‖ *
      jetKernelOneStepLineWeight C.κ (s j) (l.2 - b.2) ≤ Cp * (s j) ^ (1 + (l.1.2.order + b.1.2.order))) →
    (∀ j, (U j).FiniteAt C.κ C.ρ (s j) ∧ ((U j).normAt C.κ C.ρ (s j)).toReal ≤ U₀ ∧
      (C.c₁ / C.cΓ) * ((U j).normAt C.κ C.ρ (s j)).toReal ≤ 1 / 4) →
    (∀ j, (∀ E n a x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j Y n a x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ)^j * B₀) ∧
    (∀ j E (r : NNReal), SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) r) ∧
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = r E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ ∧
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * r E →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
          ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X := by
  obtain ⟨σ, budget, hσ, hBudget, hMarked⟩ := hMarkedRadius
  obtain ⟨A, L, hA, hL, hRun⟩ :=
    s8Stopped_runningBudget_of_receiverGuards_and_sampledCaps hShort hG C hκS hρS hCp hσ hBudget hMarked
  obtain ⟨Cuv, hCuv, hCorr⟩ := s8Stopped_uvCorrection_of_receiverGuards_and_markedBudget hShort hG hσ hBudget hMarked
  obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
  let s₀ := S.s.val / 2
  have hs₀pos : 0 < s₀ := half_pos S.s.property
  let reserve := 2 * C.ρ * Real.sqrt s₀ / min 1 S.markDegree.val
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hReserve : reserve < 1 := by
    refine (div_le_div_of_nonneg_right ?_ (le_min zero_le_one S.markDegree.property.le)).trans_lt
      hNumerical.activities.2.2.2.1
    have hs₀ : s₀ ≤ S.s.val := half_le_self S.s.property.le
    have hρ : 0 ≤ S.ρ := (by norm_num : (0 : ℝ) ≤ 2).trans S.rho
    gcongr
  let cap := (4 * budget.toReal / s₀) * (reserve ^ 2 / (1 - reserve))
  let seed t := A * (L * t) / (1 - L * t)
  let aux t := cap * ((t / (σ : ℝ)) / (1 - t / (σ : ℝ)))
  have hSeed : ContinuousAt seed 0 := by
    unfold seed
    fun_prop (disch := norm_num)
  have hAux : ContinuousAt aux 0 := by
    unfold aux
    fun_prop (disch := norm_num)
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  have hSigma : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < σ :=
    (show ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < σ from Iio_mem_nhds hσ').filter_mono nhdsWithin_le_nhds
  have hLinear : ContinuousAt (fun t : ℝ => L * t) 0 := by fun_prop
  have hQuarter : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L * t < 1 / 4 :=
    (hLinear.eventually_lt continuousAt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hSeedSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), seed t < B₀ :=
    (hSeed.eventually_lt continuousAt_const (by simpa [seed] using hB₀)).filter_mono nhdsWithin_le_nhds
  have hAuxSmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), aux t < B₀ :=
    (hAux.eventually_lt continuousAt_const (by simpa [aux] using hB₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨R, hR, hRσ, hLR, hRS, hRA⟩ :=
    (hPositive.and (hSigma.and (hQuarter.and (hSeedSmall.and hAuxSmall)))).exists
  let radius (E : Finset CoefficientRgEdge) : NNReal := ⟨R / (2 * ((E.card : ℝ) + 1)),
    div_nonneg hR.le (by positivity)⟩
  have hradius (E : Finset CoefficientRgEdge) : 0 < radius E := by
    change 0 < R / (2 * ((E.card : ℝ) + 1))
    exact div_pos hR (by positivity)
  have hPack (E : Finset CoefficientRgEdge) : (E.card : ℝ) * (radius E : ℝ) ≤ R / 2 := by
    change (E.card : ℝ) * (R / (2 * ((E.card : ℝ) + 1))) ≤ R / 2
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hR.le]
  let K := 4 * max 1 (Cp / C.cΓ) * max 1 (4 * (s₀ * B₀)) * R⁻¹
  let K' := max K (max 1 budget.toReal * (σ : ℝ)⁻¹ + Cuv)
  let r₀ E := min (min (σ : ℝ) (1 / (2 * Cuv * ((E.card : ℝ) + 1))))
    (min (radius E : ℝ) (1 / (2 * K * ((E.card : ℝ) + 1))))
  let r E := min (r₀ E) (1 / (2 * K' * ((E.card : ℝ) + 1))) / 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hK' : 0 < K' := hK.trans_le (le_max_left ..)
  have hr E : 0 < r E := by
    dsimp only [r, r₀]
    positivity [hσ', show 0 < (radius E : ℝ) from by exact_mod_cast hradius E]
  refine ⟨R, radius, r, hR, hradius, fun _ => rfl, hPack, hr, ?_⟩
  filter_upwards [hRun hR hRσ hLR.le hB₀.le hRS.le, hCorr, hMarked] with β hRun hCorr hMarked
  intro N p hm critical T s U hz hShell hPoint hOrd
  have hs : infraredScale (p.toNativeTrajectory hm critical).native.shell 0 = s₀ := T.nativeScale_zero_eq
  have hField : (p.toNativeTrajectory hm critical).fieldWeight.val = S.markDegree.val := rfl
  have hMark : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ budget := hMarked p
  have hAuxAt : (4 * (firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ).toReal / s₀) *
      (reserve ^ 2 / (1 - reserve)) * ((R / (σ : ℝ)) / (1 - R / (σ : ℝ))) ≤ B₀ := by
    refine le_trans ?_ hRA.le
    dsimp only [aux, cap]
    have hT : R / (σ : ℝ) < 1 := (div_lt_one hσ').mpr hRσ
    gcongr
    exact hBudget.ne
  have hWideRunning := hRun p hm critical hz hShell hPoint (by simpa only [hs] using hSmall)
    (by simpa only [hs, hField, reserve] using hAuxAt) hOrd
  have hRunning j :
      (∀ E n a x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun X => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField (F := E) j X n a x) q 0 (radius E)) ∧
      (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B₀) := by
    refine ⟨?_, (hWideRunning j).2⟩
    intro E n a x
    obtain ⟨q, hq⟩ := (hWideRunning j).1 E n a x
    refine ⟨q, hq.mono (by exact_mod_cast hradius E) ?_⟩
    apply ENNReal.coe_le_coe.mpr
    change (radius E : ℝ) ≤ R / ((E.card : ℝ) + 1)
    exact div_le_div_of_nonneg_left hR.le (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) E.card])
  have hsT : s 0 = s₀ := T.nativeScale_zero_eq
  have hScaleT : T.scale.val = S.s.val := rfl
  have hFieldT : T.fieldWeight.val = S.markDegree.val := rfl
  have hκSpace : C.κ * Real.sqrt (s 0) ≤ T.spatialWeight.val := by
    rw [hsT]
    change _ ≤ S.A.val
    have hbound := mul_le_mul hκS
      (Real.sqrt_le_sqrt (half_le_self S.s.property.le)) (Real.sqrt_nonneg _) S.κ.property.le
    linarith only [hbound, hG.spatialMargin, mul_nonneg S.κ.property.le (Real.sqrt_nonneg S.s.val)]
  have hs₁ : s 0 ≤ 1 := by
    rw [hsT]
    exact (half_le_self S.s.property.le).trans hG.scale_le_one
  obtain ⟨hζ, hlin, hg, hg₂, hη, hGrow, _⟩ := T.nativeWordGrowth_sevenSixths C hz
  have hWick := T.runningSourceOrdinaryWickWordBudget_allScales_of_sampledCaps σ hσ
    (zero_lt_one.trans_le C.rho_ge_one) hCp hShell hPoint hR hRσ hB₀.le hlin hg hg₂ hη hGrow
    (hMark.trans_lt hBudget) hκSpace hs₁
    (by simpa only [T.nativeScale_zero_eq, hScaleT, hFieldT, reserve, s₀] using hReserve)
    (by simpa only [T.nativeScale_zero_eq, hScaleT, hFieldT, reserve, s₀] using hAuxAt)
    (by simpa only [T.nativeScale_zero_eq, hScaleT] using hSmall) hOrd hζ
  refine ⟨hRunning, hWick, fun E => ?_⟩
  obtain ⟨Φ, hUV, hTerms, hLimit, hRadius, hTail, hAnalytic⟩ :=
    s8Stopped_runningResponse_of_wordBudget_and_uvCorrection p hm critical σ hσ hBudget C hCp.le hR
      hB₀.le hCuv radius hradius hMark (hCorr p hm critical) hShell hPoint
      (fun j => ⟨(hOrd j).1, (hOrd j).2.2⟩) hRunning E
  exact ⟨Φ, hUV, hTerms, hLimit, hRadius, hTail, fun X hX => hAnalytic X (hRadius.symm ▸ hX)⟩

end TiltedIsing.Impl.RG.Packet3

end
