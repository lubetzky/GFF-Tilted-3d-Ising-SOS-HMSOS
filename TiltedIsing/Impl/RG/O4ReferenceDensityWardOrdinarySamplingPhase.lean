-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
import TiltedIsing.Impl.RG.ReferenceUVPeriodizationIntegral
import Mathlib.Tactic

/-! # Plane waves at the sampling plateau -/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace TiltedIsing.Impl.RG

/-- The angular Fourier phase on the continuous position chart. -/
@[expose] noncomputable def o4WardSamplingPhase (q x : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing q x : ℂ))

theorem o4WardSamplingPhase_add (q x y : ℝ × ℝ) :
    o4WardSamplingPhase q (x+y) = o4WardSamplingPhase q x * o4WardSamplingPhase q y := by
  simp only [o4WardSamplingPhase, ← Complex.exp_add]
  congr 1
  simp only [momentumPairing, Prod.fst_add, Prod.snd_add, mul_add, Complex.ofReal_add]
  ring

theorem o4WardSamplingPhase_neg (q x : ℝ × ℝ) :
    o4WardSamplingPhase q (-x) = o4WardSamplingPhase (-q) x := by
  simp [o4WardSamplingPhase, momentumPairing]

theorem o4WardSamplingPhase_norm (q x : ℝ × ℝ) : ‖o4WardSamplingPhase q x‖ = 1 := by
  simp [o4WardSamplingPhase, Complex.norm_exp, Complex.mul_re]

theorem o4WardSamplingPhase_continuous (q : ℝ × ℝ) :
    Continuous (o4WardSamplingPhase q) := by
  unfold o4WardSamplingPhase momentumPairing
  fun_prop

/-- Evaluation of the kernel field uses its enlarged circular multiplier. -/
theorem o4Ward_f54Sampling_kernel_apply (D : AdaptedInfraredCutoffData) (j : ℕ) :
    (jetF54SamplingKernel D).kernel D.shell j =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j)) := by
  rfl

/-- The sampling series applies the circular multiplier to each
plane wave in the central Fourier square. -/
theorem o4Ward_f54Sampling_planeWave_filter
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z q : ℝ × ℝ)
    (hq : ‖q‖ ≤ Real.pi) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    HasSum (fun y : ℤ × ℤ => k (z-rgIntegerDisplacement y) *
      o4WardSamplingPhase q (rgIntegerDisplacement y))
      (jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) q * o4WardSamplingPhase q z) := by
  intro k
  let d := jetEnlargedSamplingRadius D j
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hker : k = shellInverseFourierInterpolation (jetCircularSamplingCutoff d) := by
    exact o4Ward_f54Sampling_kernel_apply D j
  let f : ℝ × ℝ → ℂ := fun p => jetCircularSamplingCutoff d p * o4WardSamplingPhase p z
  have hF : ContDiff ℝ ∞ (jetCircularSamplingCutoff d) :=
    (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
      (contDiff_id.const_smul _)
  have hphase : ContDiff ℝ ∞ (fun p => o4WardSamplingPhase p z) := by
    unfold o4WardSamplingPhase momentumPairing
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const)))).cexp
  have hb (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart f x = 0 := by
    let p : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    obtain ⟨i, hi⟩ := hx
    have hi' : Real.pi ≤ |2 * Real.pi * x i| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith only [mul_le_mul_of_nonneg_left hi (Real.pi_pos.le : 0 ≤ Real.pi)]
    have hp : Real.pi ≤ ‖p‖ := by
      fin_cases i
      · exact hi'.trans (norm_fst_le p)
      · exact hi'.trans (norm_snd_le p)
    have hz : jetCircularSamplingCutoff d p = 0 := by
      by_contra hne
      have hs := infraredExternalCutoffProfile_support
        (show d⁻¹ • p ∈ Function.support (fun u => (infraredExternalCutoffProfile u : ℂ)) from hne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd)] at hs
      have hpd : ‖p‖ ≤ 2 * d := by
        simpa only [mul_comm 2 d] using (inv_mul_le_iff₀ hd).mp hs
      linarith
    change jetCircularSamplingCutoff d p * _ = 0
    rw [hz, zero_mul]
  have H := jetSmoothSymbol_latticeSeries f (hF.mul hphase) hb q hq
  let e : (ℤ × ℤ) ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm
  rw [← e.hasSum_iff] at H
  have he₀ (y : ℤ × ℤ) : e y 0 = y.1 := rfl
  have he₁ (y : ℤ × ℤ) : e y 1 = y.2 := rfl
  simp only [Function.comp_apply, jetSampling_character, he₀, he₁, hker, o4WardSamplingPhase,
    rgIntegerDisplacement, f, d, jetInverseFourier_phase_shift, sub_eq_add_neg, Prod.neg_mk] at H ⊢
  exact H

/-- At every shell the circular multiplier is one on the plateau. -/
theorem o4Ward_f54Sampling_cutoff_eq_one (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (hq : ‖q‖ ≤ jetEnlargedSamplingRadius D j) :
    jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) q = 1 := by
  let d := jetEnlargedSamplingRadius D j
  have hd : 0 < d := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
  have hq' : ‖d⁻¹ • q‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using hq)
  simp [jetCircularSamplingCutoff, infraredExternalCutoffProfile_one _ hq', d]

/-- Interpolation reproduces one plane wave on its whole plateau,
at every real offset and with the signed angular momentum. -/
theorem o4Ward_f54Sampling_planeWave
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z q : ℝ × ℝ)
    (hq : ‖q‖ ≤ jetEnlargedSamplingRadius D j) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    HasSum (fun y : ℤ × ℤ => k (z-rgIntegerDisplacement y) *
      o4WardSamplingPhase q (rgIntegerDisplacement y)) (o4WardSamplingPhase q z) := by
  obtain ⟨hd, h⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ : ‖q‖ ≤ Real.pi := by linarith
  simpa only [o4Ward_f54Sampling_cutoff_eq_one D j q hq, one_mul] using
    o4Ward_f54Sampling_planeWave_filter D j z q hπ

/-- The translated row has a uniform unweighted absolute sum. The
same bound pays the plane integral of the sampling kernel. -/
theorem o4Ward_f54Sampling_row_bound :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (D : AdaptedInfraredCutoffData) (j : ℕ),
      let k := (jetF54SamplingKernel D).kernel D.shell j
      (∀ z : ℝ × ℝ, (∑' y : ℤ × ℤ, ‖k (z-rgIntegerDisplacement y)‖ₑ) ≤ C) ∧
        (∫⁻ z, ‖k z‖ₑ) ≤ C := by
  obtain ⟨C, c, _, hc, hrow⟩ := jetCircularSampling_row_bound
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun D j => ?_⟩
  intro k
  let d := jetEnlargedSamplingRadius D j
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hker : k = shellInverseFourierInterpolation (jetCircularSamplingCutoff d) := by
    exact o4Ward_f54Sampling_kernel_apply D j
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hsd : infraredScale D.shell j ≤ d := by
    calc
      _ ≤ 2 * infraredScale D.shell j := by linarith
      _ ≤ d := by
        simpa only [d, jetEnlargedSamplingRadius, one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 ‖jetAdaptedMomentumInverse D‖)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le)
  have hr (z : ℝ × ℝ) : (∑' y : ℤ × ℤ, ‖k (z-rgIntegerDisplacement y)‖ₑ) ≤
      ENNReal.ofReal C := by
    rw [hker]
    simpa using hrow (infraredScale D.shell j) d hs.le hsd hd (by linarith)
      0 le_rfl hc.le z
  refine ⟨hr, ?_⟩
  let Q := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  have hcell : (volume : Measure (ℝ × ℝ)) Q = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    simp [Q]
  rw [referencePlanar_lintegral_eq_cells (fun x => ‖k x‖ₑ)
    ((jetF54SamplingKernel D).continuous D.shell j).measurable.enorm]
  calc
    _ ≤ ∫⁻ _ in Q, ENNReal.ofReal C := by
      apply lintegral_mono
      intro z
      change (∑' y : ℤ × ℤ, ‖k (z + rgIntegerDisplacement y)‖ₑ) ≤ ENNReal.ofReal C
      rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      have he (y : ℤ × ℤ) : rgIntegerDisplacement (-y) = -rgIntegerDisplacement y := by
        ext <;> simp [rgIntegerDisplacement]
      simpa only [Equiv.neg_apply, he, ← sub_eq_add_neg] using hr z
    _ = _ := by rw [setLIntegral_const, hcell, mul_one]

end TiltedIsing.Impl.RG
