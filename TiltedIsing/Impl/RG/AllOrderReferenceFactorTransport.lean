-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceLinearFactors
import Mathlib.Tactic

/-! # Position shifts and derivative marks at an original vertex (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]) -/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
open LineDeriv

/-- Smooth momentum factors (including endpoint momentum polynomials) preserve the
adapted-cutoff reference-line carrier. -/
noncomputable def ReferenceCutoffFactor.withMultiplier {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (m : ReferenceSamplingPlane → ℂ)
    (hm : ContDiff ℝ ∞ m) : ReferenceCutoffFactor C where
  residue := fun p => m p * F.residue p
  smooth := hm.mul F.smooth

/-- The phase induced by fixing the other endpoint of an incident line at a.
It shifts the position propagator by a and does not change its support radius. -/
noncomputable def ReferenceCutoffFactor.withPositionShift {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (a : ReferenceSamplingPlane) : ReferenceCutoffFactor C :=
  F.withMultiplier (fun p => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ p a : ℂ)))
    (by
      have hi : ContDiff ℝ ∞ (fun p : ReferenceSamplingPlane => (inner ℝ p a : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((innerSL ℝ).flip a).contDiff
      fun_prop)

/-- Multiplication by a smooth symbol is genuine pointwise spectral multiplication. -/
theorem ReferenceCutoffFactor.withMultiplier_spectrum {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (m : ReferenceSamplingPlane → ℂ)
    (hm : ContDiff ℝ ∞ m) (p : ReferenceSamplingPlane) :
    (F.withMultiplier m hm).spectrum C p = m p * F.spectrum C p := by
  change (referenceAdaptedFrequencyCutoff C p : ℂ) * (m p * F.residue p) =
    m p * ((referenceAdaptedFrequencyCutoff C p : ℂ) * F.residue p)
  ring

/-- The actual Fourier amplitude has the required translation by the other endpoint. -/
theorem ReferenceCutoffFactor.withPositionShift_fourier {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (a x : ReferenceSamplingPlane) :
    𝓕 ((F.withPositionShift a).spectrum C) x = 𝓕 (F.spectrum C) (x - a) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with p
  rw [withPositionShift, withMultiplier_spectrum]
  simp only [smul_eq_mul, inner_sub_right, Complex.ofReal_sub]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- A local endpoint derivative is multiplication by its linear momentum factor. -/
noncomputable def ReferenceCutoffFactor.withPositionDerivative {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (v : ReferenceSamplingPlane) : ReferenceCutoffFactor C :=
  F.withMultiplier (fun p => -(2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ p v : ℂ))
    (by
      have hi : ContDiff ℝ ∞ (fun p : ReferenceSamplingPlane => (inner ℝ p v : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((innerSL ℝ).flip v).contDiff
      fun_prop)

/-- The endpoint derivative is identified with the actual directional derivative of the
propagator, rather than just retaining its support bound. -/
theorem ReferenceCutoffFactor.withPositionDerivative_fourier {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (v x : ReferenceSamplingPlane) :
    𝓕 ((F.withPositionDerivative v).spectrum C) x =
      (∂_{v} (𝓕 (F.spectrum C) : 𝓢(ReferenceSamplingPlane, ℂ))) x := by
  have ht : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have heq : (F.withPositionDerivative v).spectrum C =
      -(2 * (Real.pi : ℂ) * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (F.spectrum C) := by
    ext p
    rw [withPositionDerivative, withMultiplier_spectrum]
    simp [SchwartzMap.smulLeftCLM_apply, ht, smul_eq_mul, mul_assoc]
  rw [heq, SchwartzMap.lineDerivOp_fourier_eq]

/-- The prescribed adapted radial cutoff is even in the cycles-per-unit coordinates. -/
theorem referenceAdaptedFrequencyCutoff_even (C : AdaptedCutoffConvention)
    (p : ReferenceSamplingPlane) :
    referenceAdaptedFrequencyCutoff C (-p) = referenceAdaptedFrequencyCutoff C p := by
  unfold referenceAdaptedFrequencyCutoff adaptedDispersionCutoff
  simp only [pow_zero, div_one]
  convert C.chi_even
    ((C.A (referencePairCoordinates ((2 * Real.pi) • p))).1 / C.s0.1,
      (C.A (referencePairCoordinates ((2 * Real.pi) • p))).2 / C.s0.1) using 1 <;>
    simp [smul_neg, map_neg, neg_div]

/-- Reversing Fourier sign, or the orientation of an incident line, preserves the carrier. -/
noncomputable def ReferenceCutoffFactor.reverseMomentum {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) : ReferenceCutoffFactor C where
  residue := fun p => F.residue (-p)
  smooth := F.smooth.comp contDiff_neg

/-- Reflection of the multiplier is exact, using evenness of the actual cutoff. -/
theorem ReferenceCutoffFactor.reverseMomentum_spectrum {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (p : ReferenceSamplingPlane) :
    F.reverseMomentum.spectrum C p = F.spectrum C (-p) := by
  change (referenceAdaptedFrequencyCutoff C p : ℂ) * F.residue (-p) =
    (referenceAdaptedFrequencyCutoff C (-p) : ℂ) * F.residue (-p)
  rw [referenceAdaptedFrequencyCutoff_even]

/-- The source's positive-sign inverse Fourier propagator is covered by the vertex
sampling theorem, with no change to its smallness condition or support radius. -/
theorem ReferenceCutoffFactor.reverseMomentum_fourier {C : AdaptedCutoffConvention}
    (F : ReferenceCutoffFactor C) (x : ReferenceSamplingPlane) :
    𝓕 (F.reverseMomentum.spectrum C) x = 𝓕⁻ (F.spectrum C) x := by
  have heq : (F.reverseMomentum.spectrum C : ReferenceSamplingPlane → ℂ) =
      fun p => F.spectrum C (-p) := funext F.reverseMomentum_spectrum
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_comp_neg, heq]

end TiltedIsing.Impl.RG
