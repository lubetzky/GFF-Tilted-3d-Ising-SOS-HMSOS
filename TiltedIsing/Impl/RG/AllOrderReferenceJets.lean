-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation
import Mathlib.Tactic

/-! # External Taylor jets do not enlarge Fourier support

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]. Differentiating a spectral multiplier preserves its closed support;
in position space this is multiplication by a linear polynomial. Iterating gives any
finite Taylor jet, without imposing an order-dependent no-alias condition.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set
open scoped SchwartzMap FourierTransform
open LineDeriv

/-- Iterated spectral derivatives representing a finite external-momentum Taylor jet
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
noncomputable def referenceSpectralJet
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) : List ReferenceSamplingPlane →
      𝓢(ReferenceSamplingPlane, ℂ)
  | [] => f
  | v :: vs => ∂_{v} (referenceSpectralJet f vs)

/-- A directional spectral derivative cannot leave the original closed support ball. -/
theorem referenceSpectralDerivative_support (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (v : ReferenceSamplingPlane) (r : ℝ)
    (hf : Function.support f ⊆ Metric.closedBall 0 r) :
    Function.support (∂_{v} f : 𝓢(ReferenceSamplingPlane, ℂ)) ⊆ Metric.closedBall 0 r := by
  have ht : tsupport f ⊆ Metric.closedBall 0 r := closure_minimal hf Metric.isClosed_closedBall
  intro x hx
  apply ht
  by_contra hn
  have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
  apply hx
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, hd, ContinuousLinearMap.zero_apply]

/-- Any finite jet has the same support radius as the undifferentiated symbol. -/
theorem referenceSpectralJet_support (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (vs : List ReferenceSamplingPlane) (r : ℝ)
    (hf : Function.support f ⊆ Metric.closedBall 0 r) :
    Function.support (referenceSpectralJet f vs) ⊆ Metric.closedBall 0 r := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact referenceSpectralDerivative_support _ v r ih

/-- The spectral derivative has its genuine position-polynomial interpretation. -/
theorem referenceSpectralJet_fourier_cons (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (v : ReferenceSamplingPlane) (vs : List ReferenceSamplingPlane)
    (x : ReferenceSamplingPlane) :
    𝓕 (referenceSpectralJet f (v :: vs)) x =
      (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x v : ℂ) *
        𝓕 (referenceSpectralJet f vs) x := by
  rw [referenceSpectralJet, SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp [SchwartzMap.smulLeftCLM_apply, ht, smul_eq_mul, mul_assoc]

/-- Sampling remains exact for every finite Taylor jet at a degree-four original vertex.
This is a polynomial-weighted, absolutely convergent identity (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem referenceVertexTaylorJet_sampling
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) (fs : List (𝓢(ReferenceSamplingPlane, ℂ)))
    (R : ℝ) (hR : 0 ≤ R) (hsmall : 4 * R < 2 * Real.pi)
    (hdegree : fs.length + 1 ≤ 4)
    (hf : Function.support f ⊆ Metric.closedBall 0 (R / (2 * Real.pi)))
    (hfs : ∀ g ∈ fs,
      Function.support g ⊆ Metric.closedBall 0 (R / (2 * Real.pi)))
    (vs : List ReferenceSamplingPlane) :
    Summable (fun z : Fin 2 → ℤ =>
      𝓕 (referenceSpectralJet (referenceVertexSpectrum f fs) vs) (referenceLatticePoint z)) ∧
    (∑' z : Fin 2 → ℤ,
      𝓕 (referenceSpectralJet (referenceVertexSpectrum f fs) vs) (referenceLatticePoint z)) =
      ∫ x : ReferenceSamplingPlane, 𝓕 (referenceSpectralJet (referenceVertexSpectrum f fs) vs) x := by
  have hs := (referenceVertex_sampling_of_support f fs R hR hsmall hdegree hf hfs).1
  have hj := referenceSpectralJet_support (referenceVertexSpectrum f fs) vs _ hs
  apply referenceSampling_poisson
  intro x hx
  obtain ⟨i,hi⟩ := hx
  by_contra hn
  have hb : ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ ≤ 4 * R / (2 * Real.pi) :=
    by simpa using hj hn
  have hc := PiLp.norm_apply_le (WithLp.toLp 2 x) i
  have hlt : 4 * R / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hsmall
  simp only [Real.norm_eq_abs] at hc
  linarith

end TiltedIsing.Impl.RG

