-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferencePeriodizationIntegral
public import TiltedIsing.Impl.RG.AllOrderReferenceSchwartzLattice
import Mathlib.Tactic

/-!
# Sampling local reference amplitudes

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]. The Fourier convention uses cycles per lattice unit. Thus the physical
radius R is divided by 2π. No support restriction to a half reciprocal spacing is imposed.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set
open scoped SchwartzMap FourierTransform

/-- Fourier coefficients of a Euclidean spectral symbol are its Fourier transform at the
integer lattice, with exactly Mathlib's `exp(-2π i ξ·x)` normalization. -/
theorem referencePeriodizedTorus_fourierCoeff_eq
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 ≤ |x i|) → f (WithLp.toLp 2 x) = 0)
    (z : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
      (referencePeriodizedTorus (fun x => f (WithLp.toLp 2 x))) z =
      𝓕 f (referenceLatticePoint z) := by
  rw [referencePeriodizedTorus_fourierCoeff (by fun_prop) hz, SchwartzMap.fourier_coe,
    Real.fourier_eq']
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun y : ReferenceSamplingPlane =>
      Complex.exp ((↑(-2 * Real.pi * inner ℝ y (referenceLatticePoint z)) * Complex.I)) • f y)]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Pi.neg_apply, fourier_coe_apply, Int.cast_neg, div_one, PiLp.inner_apply,
    referenceLatticePoint, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  rw [← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_intCast, inv_one]
  ring

/-- Two-dimensional Poisson summation for a Schwartz spectral symbol supported strictly
inside one reciprocal spacing. Absolute summability is proved, not assumed. -/
theorem referenceSampling_poisson (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 ≤ |x i|) → f (WithLp.toLp 2 x) = 0) :
    Summable (fun z : Fin 2 → ℤ => 𝓕 f (referenceLatticePoint z)) ∧
    (∑' z : Fin 2 → ℤ, 𝓕 f (referenceLatticePoint z)) =
      ∫ x : ReferenceSamplingPlane, 𝓕 f x := by
  refine ⟨referenceSchwartz_lattice_summable (𝓕 f), ?_⟩
  have hs : Summable (UnitAddTorus.mFourierCoeff
      (referencePeriodizedTorus (fun x => f (WithLp.toLp 2 x)))) := by
    have heq : UnitAddTorus.mFourierCoeff
        (referencePeriodizedTorus (fun x => f (WithLp.toLp 2 x))) =
        fun z => 𝓕 f (referenceLatticePoint z) :=
      funext (referencePeriodizedTorus_fourierCoeff_eq f hz)
    rw [heq]
    exact referenceSchwartz_lattice_summable (𝓕 f)
  have ht := referencePeriodizedTorus_tsum_of_summable (f := fun x => f (WithLp.toLp 2 x))
    (by fun_prop) hz hs
  simp_rw [referencePeriodizedTorus_fourierCoeff_eq f hz] at ht
  have hi : (∫ x : ReferenceSamplingPlane, 𝓕 f x) = f 0 := by
    have heq : (𝓕⁻ (𝓕 f : 𝓢(ReferenceSamplingPlane, ℂ)) :
        𝓢(ReferenceSamplingPlane, ℂ)) = f := by simp
    have h := congrArg (fun g : 𝓢(ReferenceSamplingPlane, ℂ) => g 0) heq
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul] using h
  exact ht.trans hi.symm

/-- The physical product of propagators incident to one local vertex, before integrating
its position (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). Every factor is an actual Fourier transform. -/
noncomputable def referenceVertexAmplitude (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (fs : List (𝓢(ReferenceSamplingPlane, ℂ))) (x : ReferenceSamplingPlane) : ℂ :=
  𝓕 f x * (fs.map (fun g : 𝓢(ReferenceSamplingPlane, ℂ) => 𝓕 g x)).prod

/-- Momentum convolution is the pointwise product of the incident position propagators. -/
theorem referenceVertexAmplitude_eq_fourier (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (fs : List (𝓢(ReferenceSamplingPlane, ℂ))) (x : ReferenceSamplingPlane) :
    referenceVertexAmplitude f fs x = 𝓕 (referenceVertexSpectrum f fs) x := by
  induction fs generalizing f with
  | nil => simp [referenceVertexAmplitude, referenceVertexSpectrum]
  | cons g gs ih =>
    simp only [referenceVertexSpectrum, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      ← ih g, referenceVertexAmplitude, List.map_cons, List.prod_cons]

/-- The fixed-degree no-alias step in every reference contraction graph (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]).
R is the physical support radius. The number of other vertices does not enter any hypothesis
or constant. The conclusion includes both absolute summability and the exact sampling identity. -/
theorem referenceVertex_sampling_of_support
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) (fs : List (𝓢(ReferenceSamplingPlane, ℂ)))
    (R : ℝ) (hR : 0 ≤ R) (hsmall : 4 * R < 2 * Real.pi)
    (hdegree : fs.length + 1 ≤ 4)
    (hf : Function.support f ⊆ Metric.closedBall 0 (R / (2 * Real.pi)))
    (hfs : ∀ g ∈ fs,
      Function.support g ⊆ Metric.closedBall 0 (R / (2 * Real.pi))) :
    Function.support (referenceVertexSpectrum f fs) ⊆
      Metric.closedBall 0 (4 * R / (2 * Real.pi)) ∧
    (∀ z : Fin 2 → ℤ, z ≠ 0 →
      referenceVertexSpectrum f fs (referenceLatticePoint z) = 0) ∧
    Summable (fun z : Fin 2 → ℤ => referenceVertexAmplitude f fs (referenceLatticePoint z)) ∧
    (∑' z : Fin 2 → ℤ, referenceVertexAmplitude f fs (referenceLatticePoint z)) =
      ∫ x : ReferenceSamplingPlane, referenceVertexAmplitude f fs x := by
  have hbound : ((fs.length + 1 : ℕ) : ℝ) * (R / (2 * Real.pi)) ≤
      4 * R / (2 * Real.pi) := by
    have hd : ((fs.length + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hdegree
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hd
      (show 0 ≤ R / (2 * Real.pi) by positivity)
  have hsupp := (referenceVertexSpectrum_support f fs (R / (2 * Real.pi)) hf hfs).trans
    (Metric.closedBall_subset_closedBall hbound)
  have hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 ≤ |x i|) →
      referenceVertexSpectrum f fs (WithLp.toLp 2 x) = 0 := by
    intro x hx
    obtain ⟨i,hi⟩ := hx
    by_contra h
    have hnorm : ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ ≤
        4 * R / (2 * Real.pi) := by simpa using hsupp h
    have hcomp := PiLp.norm_apply_le (WithLp.toLp 2 x) i
    have hlt : 4 * R / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hsmall
    simp only [PiLp.toLp_apply, Real.norm_eq_abs] at hcomp
    linarith
  refine ⟨hsupp, referenceVertexSpectrum_noAlias f fs R hR hsmall hdegree hf hfs, ?_⟩
  simpa only [referenceVertexAmplitude_eq_fourier] using
    referenceSampling_poisson (referenceVertexSpectrum f fs) hz

end TiltedIsing.Impl.RG

