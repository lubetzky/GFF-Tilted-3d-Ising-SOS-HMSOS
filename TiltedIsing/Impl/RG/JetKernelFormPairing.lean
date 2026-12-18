-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelForm
public import TiltedIsing.Impl.RG.JetKernelPairing
import Mathlib.Tactic

/-!
# Joint kernel and spectral pairing

The proof of Lemma 5.30 [`lem:source-endpoints-localization`]. The relative kernel is
summed inside the spectral integral. The spectral parameter can be a
product of finite spectral measures; `G` includes the relative Fourier
phases and derivative multipliers. Thus no density assumption on the
remaining legs is needed. The normalization is that of
`shellInverseFourierInterpolation`, including `(2π)⁻²`.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Uniform bound for the genuine periodization, obtained from its
absolutely convergent Fourier series. -/
theorem jetDensityPeriodization_norm_le (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (q : ℝ × ℝ) :
    ‖jetDensityPeriodization f q‖ ≤ ∑' y : Fin 2 → ℤ,
      ‖shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ))‖ := by
  rw [← (jetDensityPeriodization_hasSum f hf hz q).tsum_eq]
  have he (y : Fin 2 → ℤ) :
      ‖shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
        Complex.exp (Complex.I *
          (momentumPairing q ((y 0 : ℝ), (y 1 : ℝ)) : ℂ))‖ =
        ‖shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ))‖ := by
    simp [norm_mul, Complex.norm_exp]
  simpa only [he] using norm_tsum_le_tsum_norm
    (jetDensityPeriodization_hasSum f hf hz q).summable.norm

/-- Kernel-relative Fubini with a common integrable spectral majorant.
The conclusion is a convergent series of integrals, not just an identity
between potentially divergent `tsum` values. -/
theorem jetKernel_relative_integral {Z Ω : Type*} [Countable Z] [MeasurableSpace Ω]
    (k : Z → ℂ) (hk : Summable (fun z => ‖k z‖))
    (μ : Measure Ω) (G : Z → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    HasSum (fun z => k z * ∫ q, G z q ∂μ)
      (∫ q, ∑' z, k z * G z q ∂μ) := by
  have hb : ∀ᵐ q ∂μ, ∀ z, ‖G z q‖ ≤ g q := ae_all_iff.mpr hbound
  have hs : ∀ᵐ q ∂μ, Summable (fun z => ‖k z‖ * g q) :=
    Filter.Eventually.of_forall fun q => hk.mul_right (g q)
  have hc := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun z q => k z * G z q)
    (f := fun q => ∑' z, k z * G z q)
    (fun z q => ‖k z‖ * g q)
    (fun z => (hG z).const_mul _)
    (fun z => by
      filter_upwards [hbound z] with q hq
      simpa only [norm_mul] using mul_le_mul_of_nonneg_left hq (norm_nonneg (k z)))
    hs
    (by simpa only [tsum_mul_right] using hg.const_mul (∑' z, ‖k z‖))
    (by
      filter_upwards [hb] with q hq
      exact (Summable.of_norm ((hk.mul_right (g q)).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hq z) (norm_nonneg _)))).hasSum)
  simpa only [integral_const_mul] using hc

/-- After the freely summed anchor has been evaluated: the
whole relative-position kernel series can be taken inside the remaining
spectral measures. This is the joint relative-position/Fubini bridge. -/
theorem JetKernel.relative_density_pairing {Ω : Type*} [MeasurableSpace Ω]
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ)
    (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q) (μ : Measure Ω)
    (G : RGAnchoredPositionTuple n → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    (∑' z : RGAnchoredPositionTuple n, K.value (n + 1) a z.val *
      ∑' y : Fin 2 → ℤ,
        shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
          ∫ q, Complex.exp (Complex.I *
            (momentumPairing (Q q) ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * G z q ∂μ) =
      ∫ q, jetDensityPeriodization f (Q q) *
        (∑' z : RGAnchoredPositionTuple n, K.value (n + 1) a z.val * G z q) ∂μ := by
  have hGi (z : RGAnchoredPositionTuple n) : Integrable (G z) μ :=
    hg.mono' (hG z) (hbound z)
  simp_rw [(jetDensity_measure_pairing f hf hz Q hQ μ _ (hGi _)).tsum_eq]
  let C := ∑' y : Fin 2 → ℤ,
    ‖shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ))‖
  have hD : AEStronglyMeasurable (fun q => jetDensityPeriodization f (Q q)) μ := by
    let T : C(UnitAddTorus (Fin 2), ℂ) := ⟨_,
      infraredCentralTorusLift_continuous
        (hf.comp (by fun_prop [infraredUnitChart])).continuous hz⟩
    have hc : Continuous (fun q : ℝ × ℝ =>
        ![(q.1 / (2 * Real.pi) : UnitAddCircle),
          (q.2 / (2 * Real.pi) : UnitAddCircle)]) := by fun_prop
    exact ((T.continuous.comp hc).measurable.comp hQ).aestronglyMeasurable
  have hGb (z : RGAnchoredPositionTuple n) : ∀ᵐ q ∂μ,
      ‖jetDensityPeriodization f (Q q) * G z q‖ ≤ C * g q := by
    filter_upwards [hbound z] with q hq
    rw [norm_mul]
    exact mul_le_mul (jetDensityPeriodization_norm_le f hf hz (Q q)) hq
      (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))
  have hh := jetKernel_relative_integral (fun z : RGAnchoredPositionTuple n =>
    K.value (n + 1) a z.val) hK μ
    (fun z q => jetDensityPeriodization f (Q q) * G z q)
    (fun z => hD.mul (hG z)) (fun q => C * g q) (hg.const_mul C) hGb
  rw [hh.tsum_eq]
  apply integral_congr_ae
  filter_upwards with q
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  ring

end TiltedIsing.Impl.RG
