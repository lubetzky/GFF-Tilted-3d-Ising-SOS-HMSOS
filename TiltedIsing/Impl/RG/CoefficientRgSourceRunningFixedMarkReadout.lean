-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickTaylor
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import Mathlib.Tactic

/-! # Signed Taylor readouts of absolutely summable Wick rows -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

/-- Absolute summability of the radius-weighted source-basis rows
allows the signed Taylor readout to commute with the Wick sum.
The ordered tuple can contain repeated source labels. -/
theorem coefficientRgSourceTaylorReadout_tsum_of_weightedBasis
    {I : Type*} {E : Finset CoefficientRgEdge}
    (f : I → CoefficientRgFiniteSource E → ℂ) {R : NNReal} (hR : 0 < R)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ)))
    (h : Summable fun a : I × ℕ =>
      (∑ e : Fin a.2 → E, ‖coefficientRgSourceTaylorReadout (f a.1) e‖) * (R : ℝ) ^ a.2)
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTaylorReadout (fun A => ∑' i, f i A) e =
      ∑' i, coefficientRgSourceTaylorReadout (f i) e := by
  let q (i : I) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f i) 0
  have hQ : Summable fun a : I × ℕ => ‖q a.1 a.2‖ * (R : ℝ) ^ a.2 :=
    h.of_nonneg_of_le (fun _ => by positivity) (fun a => mul_le_mul_of_nonneg_right
      (coefficientRgSourceTaylor_operatorNorm_le (f a.1) a.2) (by positivity))
  have hR' : (0 : ℝ) < R := hR
  have hq (i : I) : HasFPowerSeriesOnBall (f i) (q i) 0 R := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant (f i)
      hR' (hf i) (hQ.prod_factor i)
  have hs (n : ℕ) : Summable fun i => ‖q i n‖ := by
    have h := ((hQ.prod_symm.prod_factor n).mul_right ((R : ℝ) ^ n)⁻¹)
    simpa only [Prod.swap, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR'.ne'), mul_one] using h
  have hp := firstSource_hasFPowerSeriesOnBall_tsum f q 0 R hR hq hQ
  exact coefficientRgSourceTaylorReadout_sum_rows f _ (fun i => (hq i).analyticAt) hs hp e

/-- For the actual raw Wick contraction, the signed Taylor readout is
the sum of the signed row readouts on the same retained word. -/
theorem sourceRGRawColorContraction_taylorReadout_eq_wickSum_of_weightedBasis
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (K : CoefficientRgFiniteSource E → Fin (r + 1) → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    {R : NNReal} (hR : 0 < R) :
    let f (u : SourceRGOutgoingWickIndex d) (A : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm G d (K A) α x u
    (∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ))) →
    (Summable fun a : SourceRGOutgoingWickIndex d × ℕ =>
      (∑ e : Fin a.2 → E, ‖coefficientRgSourceTaylorReadout (f a.1) e‖) * (R : ℝ) ^ a.2) →
    ∀ {m : ℕ} (e : Fin m → E),
      coefficientRgSourceTaylorReadout (fun A =>
        sourceRGRawColorContraction G (r + 1) d (K A) d.external α x) e =
        ∑' i, coefficientRgSourceTaylorReadout (f i) e := by
  intro f hf hMass m e
  obtain ⟨_, _, hAbs, _⟩ := coefficientRgSource_hasPowerSeries_tsum_of_weightedBasis f hR hf hMass
  have hR' : (0 : ℝ) < R := hR
  have he : (fun A => sourceRGRawColorContraction G (r + 1) d (K A) d.external α x) =ᶠ[nhds 0]
      fun A => ∑' i, f i A := by
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hR'] with A hA
    exact (sourceRGRawColorContraction_hasSum_of_wickRows G d (K A) α x (hAbs A hA)).tsum_eq.symm
  unfold coefficientRgSourceTaylorReadout
  rw [((he.iteratedFDeriv (𝕜 := ℂ) m).eq_of_nhds)]
  exact coefficientRgSourceTaylorReadout_tsum_of_weightedBasis f hR hf hMass e

end TiltedIsing.Impl.RG

end
