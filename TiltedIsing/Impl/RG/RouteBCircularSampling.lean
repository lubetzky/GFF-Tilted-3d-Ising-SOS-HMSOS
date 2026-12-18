-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import TiltedIsing.Impl.RG.JetKernelSampling
import Mathlib.Tactic

/-! # Circular lattice sampling at a fixed source radius -/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace TiltedIsing.Impl.RG

/-- A circular sampler applies its Fourier filter to a central-cell wave. -/
theorem routeB_circularSampling_planeWave_filter
    (d : ℝ) (hd : 0 < d) (hchart : 2 * d < Real.pi) (z q : ℝ × ℝ)
    (hq : ‖q‖ ≤ Real.pi) :
    let k := shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
    HasSum (fun y : ℤ × ℤ => k (z-rgIntegerDisplacement y) *
      o4WardSamplingPhase q (rgIntegerDisplacement y))
      (jetCircularSamplingCutoff d q * o4WardSamplingPhase q z) := by
  intro k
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
  simp only [Function.comp_apply, jetSampling_character, he₀, he₁, k, o4WardSamplingPhase,
    rgIntegerDisplacement, f, jetInverseFourier_phase_shift, sub_eq_add_neg, Prod.neg_mk] at H ⊢
  exact H

/-- Circular sampling is exact on its plateau. -/
theorem routeB_circularSampling_cutoff_eq_one (d : ℝ) (hd : 0 < d) (q : ℝ × ℝ)
    (hq : ‖q‖ ≤ d) :
    jetCircularSamplingCutoff (d) q = 1 := by
  have hq' : ‖d⁻¹ • q‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using hq)
  simp [jetCircularSamplingCutoff, infraredExternalCutoffProfile_one _ hq']

end TiltedIsing.Impl.RG
