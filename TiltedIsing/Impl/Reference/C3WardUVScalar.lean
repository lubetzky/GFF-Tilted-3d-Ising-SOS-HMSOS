-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputRestartReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier
import Mathlib.Tactic

/-! # Fourier recovery of the signed quadratic UV coefficient

The proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]. At every finite cutoff
recover the unsmoothed coefficient of its complete signed measure from
the smoothed coefficient with the same Gaussian transfer.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem densityPhase_norm (L : ℝ) (p : ℤ × ℤ) (x : ReferenceUVSquareTorus L) :
    ‖referenceUV_densityPhase L p x‖ = 1 := by
  simp [referenceUV_densityPhase, fourier_apply]

/-- A periodic Fourier character splits the convolution of two finite
signed complex measures into the product of their two Fourier pairings. -/
theorem nativeUVC3_scalarConvolution_fourier
    (L : ℝ) [Fact (0 < L)] (p : ℤ × ℤ)
    (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let f := referenceUV_densityPhase L p
    (∫ᵛ z, f z ∂[B; referenceUV_torusScalarConvolution L μ ν]) =
      (∫ᵛ x, f x ∂[B; μ]) * (∫ᵛ y, f y ∂[B; ν]) := by
  intro B f
  rw [referenceUV_torusScalarConvolution_pair L μ ν f (continuous_densityPhase L p).measurable
    1 (fun z => (densityPhase_norm L p z).le)]
  simp_rw [show ∀ x y, f (x+y) = f x * f y from densityPhase_add L p,
    referenceTorus_vectorIntegral_const_mul]
  let c := ∫ᵛ y, f y ∂[B; ν]
  change (∫ᵛ x, f x * c ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  simp_rw [show ∀ x, f x * c = c * f x from fun x => mul_comm _ _]
  rw [referenceTorus_vectorIntegral_const_mul]
  exact mul_comm _ _

/-- For the actual finite signed C.3 quadratic coefficient, divide the
Fourier pairing of the smoothed measure by the transform of its own
Gaussian. Contact mass is included because the proof uses a pairing
of the full signed measures. -/
theorem packet7C3WardUVScalar_fourier_eq_smoothed_div
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (t : NativeUVC3TopDilation) (M r : ℕ) (χ : Fin 2 → Bool)
    (hv : Continuous (nativeUVTorusPotential L w hL hw)) (p : ℤ × ℤ) :
    let W := nativeUVC3TopCoefficient L w hL hw t 0 M r χ Fin.elim0 (.inr 1)
    let μ := W.map (referenceUV_torusScalarDisplacement L)
    let B := ContinuousLinearMap.mul ℝ ℂ
    let f := referenceUV_densityPhase L p
    (∫ᵛ x, f x ∂[B; μ]) =
      (∫ᵛ y, f (referenceUV_toSquareTorus L y) ∂[B; nativeUVC3TopSmoothed L w hL hw t M r χ]) /
        gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L p := by
  intro W μ B f
  let v := nativeUVTorusPotential L w hL hw
  let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
  let ν := referenceUV_torusScalarConvolution L μ ρ
  let lift := referenceUV_squareCellLift L
  have vertices : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure W.variation :=
    topCoefficient_finiteVariation L hL w hw hv t 0 M χ Fin.elim0 (.inr 1)
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv
  have : IsFiniteMeasure ν.variation := referenceUV_torusScalarConvolution_finiteVariation L μ ρ
  have hS : nativeUVC3TopSmoothed L w hL hw t M r χ = ν.map lift := by
    rw [nativeUVC3TopSmoothed_eq_lifted L w hL hw t M r χ hv]
    change (referenceUV_torusScalarSmoothDisplacement L ρ W).map lift = _
    rw [referenceUV_torusScalarSmoothDisplacement_apply]
  have hf : Measurable f := (continuous_densityPhase L p).measurable
  have hn x : ‖f x‖ = 1 := densityPhase_norm L p x
  have hq : Measurable (referenceUV_toSquareTorus L) := referenceUV_toSquareTorus_measurable L
  have htest : ν.Integrable ((f ∘ referenceUV_toSquareTorus L) ∘ lift) :=
    Integrable.of_bound ((hf.comp hq).comp (referenceUV_squareCellLift_measurable L)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun _ => (hn _).le)
  have hmap : (∫ᵛ y, f (referenceUV_toSquareTorus L y) ∂[B; ν.map lift]) =
      ∫ᵛ x, f x ∂[B; ν] := by
    have h := VectorMeasure.integral_map (μ := ν) (B := B) (referenceUV_squareCellLift_measurable L)
      (hf.comp hq).aestronglyMeasurable htest
    refine h.trans ?_
    change (∫ᵛ x, f (referenceUV_toSquareTorus L (referenceUV_squareCellLift L x)) ∂[B; ν]) = _
    simp_rw [referenceUV_squareCellLift_quotient L]
  have hρ : (∫ᵛ x, f x ∂[B; ρ]) = referenceUV_potentialFourier L v p := by
    have hvi : Integrable v := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [referenceUV_pair_withDensityᵥ volume v hvi f hf 1 (fun x => (hn x).le)]
    unfold referenceUV_potentialFourier
    simp only [f, mul_comm]
  let T := L / w
  have hT : 0 < T := div_pos hL hw
  have : Fact (0 < w*T) := ⟨mul_pos hw hT⟩
  have hwidth : gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L p =
      referenceUV_potentialFourier L v p :=
    congrFun (width_transfer_cast w T L hw hT (mul_div_cancel₀ _ hw.ne')) p
  have hne : gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L p ≠ 0 := by
    have hh : gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) (w*T) p ≠ 0 := by
      rw [gmt20NativeUVWidthGaussian_transfer_eq_torus nativeUVC3Parameters w T hw hT,
        referencePlanar_widthTorusPotential_fourier T w hT hw, gaussianWeight_eq_exp]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    rwa [mul_div_cancel₀ L hw.ne'] at hh
  rw [hS, hmap, nativeUVC3_scalarConvolution_fourier L p μ ρ, hρ, ← hwidth,
    mul_div_cancel_right₀ _ hne]

end TiltedIsing.Impl.Reference
