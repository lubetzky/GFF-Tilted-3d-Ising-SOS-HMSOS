-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticMass
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticPairing
import TiltedIsing.Impl.Reference.C3WardShellMass
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-! # Total-variation plane limit of the localized kinetic subtraction -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The kinetic coefficient on the actual restored period has a signed
plane limit in total variation on the same pinned two-field carrier
as the ordinary C.3 input. The signed inverse Fourier transform is
used before taking the variation of the difference. -/
theorem tendsto_nativeCenteredC3KineticCoefficient_variation
    (P : GMT20Parameters) (s : ℝ) (j : ℕ) (z a : ℂ) (w : ℤˣ) :
    let m q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 j z w q
    let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map nativeCenteredKineticPositions
    IsFiniteMeasure ν.variation ∧
      Tendsto (fun T : ℝ => (nativeCenteredC3KineticCoefficient P s T j z a w - ν).variation
        univ) atTop (𝓝 0) := by
  intro m ν
  let t : ℝ := 2 / (2:ℝ)^j
  let c₀ : ℂ := a^2 * (s : ℂ)^3
  let m₀ := nativeCenteredKineticSymbol P 2 j z w
  let f := shellInverseFourierInterpolation m
  let cell (L : ℝ) := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let u (L : ℝ) := (cell L).indicator (torusProbeKernel 4 L m)
  let μ : Measure (ℝ × ℝ) := volume
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmooth : ContDiff ℝ ∞ m :=
    contDiff_const.mul (kineticSymbol_smooth P (by norm_num) j z w)
  have hsupport (y : ℝ × ℝ) (hy : 4 ≤ planeNorm y) : m y = 0 := by
    dsimp only [m]
    have hy' : 2 * (2 : ℝ) ≤ planeNorm y := by linarith only [hy]
    rw [kineticSymbol_support P (by norm_num) j z w y hy', mul_zero]
  have hf : Continuous f :=
    (shellInverseFourierInterpolation_contDiff_of_smooth_compact _
      hsmooth (hasCompactSupport_probeMultiplier 4 hsupport)).continuous
  obtain ⟨B, d, hB, hd, hdec⟩ := kineticSymbol_decay_chirality P w
  let M := ‖c₀‖ * (B * ‖z‖ * P.sqrtDisc * t^3)
  have hM : 0 ≤ M := by positivity [P.sqrtDisc_pos]
  have hdec' (y : ℝ × ℝ) : ‖f y‖ ≤ M * Real.exp (-d * √(t * ‖y‖)) := by
    change ‖shellInverseFourierInterpolation (fun q => c₀ * m₀ q) y‖ ≤ _
    rw [shellInverseFourierInterpolation_const_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hdec P rfl (by norm_num) j z y) (norm_nonneg c₀)).trans_eq
      (by dsimp only [M]; ring)
  have hdecImages (y : ℝ × ℝ) : ‖f y‖ ≤ M * Real.exp (-(d/2) * √(t * momentumNorm y)) := by
    have hnorm : momentumNorm y ≤ 4 * ‖y‖ :=
      (momentumNorm_le_sqrt_two_mul_productNorm y).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg y))
    have hs : √(t * momentumNorm y) ≤ 2 * √(t * ‖y‖) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hnorm ht.le]
    refine (hdec' y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    nlinarith only [mul_le_mul_of_nonneg_left hs hd.le]
  obtain ⟨K, hK, hImages⟩ := packet7C3_imageSeries_norm_le (d/2) (by positivity)
  let J (y : ℝ × ℝ) := Real.exp (-((d/2)/2) * √(t * ‖y‖))
  have hJpos (y) : 0 ≤ J y := Real.exp_nonneg _
  have hJ : Integrable J μ := by
    have HW := (referenceUV_planar_weight_integrable ((d/2)/2) (by positivity)).comp_smul ht.ne'
    have hc : Continuous J := by unfold J; fun_prop
    apply HW.mono' hc.aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hJpos y)]
      change J y ≤ ((1 + ‖t • y‖)^2) * Real.exp (-((d/2)/2) * √‖t • y‖)
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact le_mul_of_one_le_left (hJpos y)
        (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg ht.le (norm_nonneg y))))
  have hF (y : ℝ × ℝ) : ‖f y‖ ≤ M * J y := by
    refine (hdec' y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    nlinarith only [mul_nonneg hd.le (Real.sqrt_nonneg (t * ‖y‖))]
  have hfI : Integrable f μ :=
    (hJ.const_mul M).mono' hf.aestronglyMeasurable (ae_of_all _ hF)
  have hmeas (L : ℝ) : Measurable (u L) :=
    (kineticKernel_continuous 4 L m).measurable.indicator Metric.isClosed_closedBall.measurableSet
  have huI (L : ℝ) : Integrable (u L) μ :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (kineticKernel_integrable 4 L m)
  have hdom : ∀ᶠ L : ℝ in atTop, ∀ y : ℝ × ℝ, ‖u L y‖ ≤ M*K * J y := by
    filter_upwards [eventually_ge_atTop (Real.pi / (2*t)), eventually_gt_atTop (0 : ℝ)] with L hL hp y
    have hscale : Real.pi / 2 ≤ L*t := by
      have he := (div_le_iff₀ (show 0 < 2*t by positivity)).mp hL
      linarith
    by_cases hy : y ∈ cell L
    · rw [show u L y = torusProbeKernel 4 L m y from indicator_of_mem hy _]
      rw [torusProbeKernel, irModeSum_eq_image (by norm_num) m hsmooth hsupport hp]
      have hnorm : ‖y‖ ≤ L / 2 := by simpa only [cell, Metric.mem_closedBall, dist_zero_right] using hy
      exact hImages t L ht hp hscale y hnorm M hM f hdecImages
    · rw [show u L y = 0 from indicator_of_notMem hy _, norm_zero]
      exact mul_nonneg (mul_nonneg hM hK.le) (hJpos y)
  have hpoint (y : ℝ × ℝ) : Tendsto (fun L => u L y) atTop (𝓝 (f y)) := by
    have h := tendsto_torusProbeKernel_atTop 4 (by norm_num) m hsmooth hsupport
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => y) atTop (𝓝 y))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2*‖y‖)] with L hL
    exact (indicator_of_mem (show y ∈ cell L by
      simpa only [cell, Metric.mem_closedBall, dist_zero_right, le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
        using hL) _).symm
  have hl : Tendsto (fun L => ∫⁻ y, ‖u L y-f y‖ₑ ∂μ) atTop (𝓝 0) := by
    let Bnd (y : ℝ × ℝ) := (M*K+M) * J y
    have hBnd : Integrable Bnd μ := hJ.const_mul _
    have hn (y : ℝ × ℝ) : ‖Bnd y‖ₑ = ENNReal.ofReal (Bnd y) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by positivity) (hJpos y))]
    have hfin : (∫⁻ y, ENNReal.ofReal (Bnd y) ∂μ) ≠ ⊤ := by
      simp_rw [← hn]
      exact (hasFiniteIntegral_iff_enorm.mp hBnd.2).ne
    have H := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
      (f := fun _ => 0) (fun y => ENNReal.ofReal (Bnd y))
      (Eventually.of_forall fun L => ((hmeas L).sub hf.measurable).enorm) ?_ hfin
      (ae_of_all _ fun y => by simpa using ((hpoint y).sub_const (f y)).enorm)
    · simpa using H
    · filter_upwards [hdom] with L hL
      exact ae_of_all _ fun y => by
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans ((add_le_add (hL y) (hF y)).trans_eq (by unfold Bnd; ring))
  have hμL (L : ℝ) : ((μ.restrict (cell L)).withDensityᵥ (torusProbeKernel 4 L m)) =
      μ.withDensityᵥ (u L) := by
    ext B hB
    rw [withDensityᵥ_apply (kineticKernel_integrable 4 L m) hB, withDensityᵥ_apply (huI L) hB]
    change (∫ y in B, torusProbeKernel 4 L m y ∂μ.restrict (cell L)) =
      ∫ y in B, (cell L).indicator (torusProbeKernel 4 L m) y ∂μ
    rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_restrict hB, Set.inter_comm]
  have hvar (L : ℝ) : (nativeCenteredC3KineticCoefficient P s L j z a w - ν).variation univ ≤
      ∫⁻ y, ‖u L y-f y‖ₑ ∂μ := by
    have heq : nativeCenteredC3KineticCoefficient P s L j z a w - ν =
        (μ.withDensityᵥ (u L-f)).map nativeCenteredKineticPositions := by
      unfold nativeCenteredC3KineticCoefficient pinnedKineticCoefficient
      change ((μ.restrict (cell L)).withDensityᵥ (torusProbeKernel 4 L m)).map
          nativeCenteredKineticPositions - (μ.withDensityᵥ f).map nativeCenteredKineticPositions = _
      rw [hμL, withDensityᵥ_sub (huI L) hfI]
      ext B hB
      simp only [sub_apply, VectorMeasure.map_apply _ kineticPositions_measurable hB]
    rw [heq]
    have hn : ((μ.withDensityᵥ (u L-f)).map nativeCenteredKineticPositions).variation ≤
        (μ.withDensityᵥ (u L-f)).variation.map nativeCenteredKineticPositions :=
      VectorMeasure.variation_map_le
    refine (Measure.le_iff.mp hn univ MeasurableSet.univ).trans_eq ?_
    rw [Measure.map_apply kineticPositions_measurable MeasurableSet.univ, preimage_univ,
      Measure.variation_withDensityᵥ ((huI L).sub hfI), withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rfl
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) hvar⟩
  have : IsFiniteMeasure (μ.withDensityᵥ f).variation := by
    rw [Measure.variation_withDensityᵥ hfI]
    exact ⟨by simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      using (hasFiniteIntegral_iff_enorm.mp hfI.2)⟩
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

end TiltedIsing.Impl.Reference.Packet7R1
