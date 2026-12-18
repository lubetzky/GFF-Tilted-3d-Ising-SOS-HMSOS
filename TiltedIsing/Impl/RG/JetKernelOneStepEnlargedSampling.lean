-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAdaptedSampling
public import TiltedIsing.Impl.RG.JetKernelSamplingRow
import TiltedIsing.Impl.RG.JetKernelLowConvolution
import Mathlib.Tactic

/-!
# Circular sampling enclosing the adapted low region

 The sampling radius is an independent
Fourier parameter. The engineering scale and the weights stay at the
source shell scale.
-/

public section
open Classical MeasureTheory
open scoped ContDiff ENNReal
namespace TiltedIsing.Impl.RG

/-- Circular sampling at plateau radius `d`, using the fixed Gevrey profile. -/
@[expose] noncomputable def jetCircularSamplingCutoff (d : ℝ) (q : ℝ × ℝ) : ℂ :=
  infraredExternalCutoffProfile (d⁻¹ • q)

/-- The circular sampling plateau radius enclosing every adapted momentum. -/
@[expose] noncomputable def jetEnlargedSamplingRadius (D : AdaptedInfraredCutoffData)
    (h : ℕ) : ℝ :=
  max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)

/-- The support margin follows from the circular and adapted chart
margins on the original data. -/
theorem jetEnlargedSamplingRadius_chart (D : AdaptedInfraredCutoffData) (h : ℕ)
    (hm : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell h) < Real.pi) :
    0 < jetEnlargedSamplingRadius D h ∧ 2 * jetEnlargedSamplingRadius D h < Real.pi := by
  have hs : 0 < infraredScale D.shell h :=
    div_pos D.shell.dStar.property (by positivity)
  have hh : 4 * infraredScale D.shell h < Real.pi :=
    (mul_le_mul_of_nonneg_left
      (by simpa [infraredScale] using jetKernelOneStep_scale_antitone D.shell (Nat.zero_le h))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_lt D.shell.chart_radius
  unfold jetEnlargedSamplingRadius
  rcases le_total 1 ‖jetAdaptedMomentumInverse D‖ with hA | hA
  · rw [max_eq_right hA]
    exact ⟨by positivity, by linarith only [hm]⟩
  · rw [max_eq_left hA]
    exact ⟨by positivity, by linarith only [hh]⟩

/-- Exact circular sampling for all spectral jets inside the chosen plateau. -/
theorem JetLowFunction.jet_sampling_circularRadius
    {R d : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (hd : 0 < d) (hR : R ≤ d) (hchart : 2 * d < Real.pi)
    (m : JetMultiIndex) (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        (φ.jet m).value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) ((φ.jet m).value z) := by
  have hπ : R ≤ Real.pi := by linarith
  have hsm : ContDiff ℝ ∞ (jetCircularSamplingCutoff d) :=
    (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
      (contDiff_id.const_smul _)
  have hb (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
      infraredUnitChart (jetCircularSamplingCutoff d) x = 0 := by
    by_contra hne
    let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hq : ‖d⁻¹ • q‖ ≤ 2 := by
      have hc : d⁻¹ • q ∈ Function.support (fun u => (infraredExternalCutoffProfile u : ℂ)) := by
        intro hz
        apply hne
        change (infraredExternalCutoffProfile (d⁻¹ • q) : ℂ) = 0
        exact hz
      simpa using infraredExternalCutoffProfile_support hc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)] at hq
    have hqd : ‖q‖ ≤ 2 * d := by
      simpa [mul_comm] using (inv_mul_le_iff₀ hd).mp hq
    obtain ⟨i, hi⟩ := hx
    have hx' : Real.pi ≤ |2 * Real.pi * x i| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith only [mul_le_mul_of_nonneg_left hi (Real.pi_pos.le : 0 ≤ Real.pi)]
    have hqx : Real.pi ≤ ‖q‖ := by
      fin_cases i
      · exact hx'.trans (norm_fst_le q)
      · exact hx'.trans (norm_snd_le q)
    linarith
  have hh := (φ.jet m).smoothFilter_hasSum hπ (jetCircularSamplingCutoff d) hsm hb z
  rw [(φ.jet m).value_eq_integral_phase]
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [(φ.jet m).support] with q hq
  have hnorm := (jetSignedCoordinates_norm_le α q).trans (hq.trans hR)
  have hscaled : ‖d⁻¹ • jetSignedCoordinates α q‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using hnorm)
  simp [jetCircularSamplingCutoff, infraredExternalCutoffProfile_one _ hscaled]

/-- The adapted momentum region is contained in the enlarged circular plateau. -/
theorem jetAdaptedLowRegion_subset_enlargedBall (D : AdaptedInfraredCutoffData) (h : ℕ) :
    jetAdaptedLowRegion D h ⊆ Metric.closedBall 0 (jetEnlargedSamplingRadius D h) := by
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (jetShell_norm_le_adaptedMomentumInverse D q).trans
  have hs : 0 < infraredScale D.shell h :=
    div_pos D.shell.dStar.property (by positivity)
  exact (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- All jets in the circle enclosing the adapted low region satisfy
exact sampling with the enlarged circular kernel at this scale. -/
theorem JetLowFunction.jet_sampling_enlarged
    {α : Fin 4} (D : AdaptedInfraredCutoffData) (h : ℕ)
    (φ : JetLowFunction (‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)) α)
    (hm : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell h) < Real.pi)
    (m : JetMultiIndex) (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (jetCircularSamplingCutoff (jetEnlargedSamplingRadius D h))
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        (φ.jet m).value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) ((φ.jet m).value z) := by
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_chart D h hm
  refine φ.jet_sampling_circularRadius hd ?_ hchart m z
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by
    have hs : 0 < infraredScale D.shell h := div_pos D.shell.dStar.property (by positivity)
    positivity)

end TiltedIsing.Impl.RG
