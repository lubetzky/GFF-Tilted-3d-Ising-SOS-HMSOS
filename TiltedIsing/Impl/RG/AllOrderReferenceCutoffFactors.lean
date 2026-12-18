-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
public import TiltedIsing.Impl.RG.AllOrderReferenceJets
import Mathlib.Tactic

/-!
# Adapted-cutoff reference factors

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]: at positive infrared cutoff the residue of an incident propagator,
after removing its adapted outer cutoff, is smooth. It can include the endpoint's
momentum polynomial and the translation phase from the other endpoint. Compact support
and Schwartz decay are proved here from the cutoff, rather than required as extra bounds.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff

/-- An incident reference line with the prescribed adapted outer cutoff and a smooth
infrared-regulated residue (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). There is no decay or support hypothesis
on the residue. Degree, graph order, and Taylor-jet order are not part of this carrier. -/
structure ReferenceCutoffFactor (C : AdaptedCutoffConvention) where
  residue : ReferenceSamplingPlane → ℂ
  smooth : ContDiff ℝ ∞ residue

/-- The actual Fourier multiplier of an incident reference line with outer cutoff. -/
noncomputable def ReferenceCutoffFactor.multiplier (C : AdaptedCutoffConvention)
    (F : ReferenceCutoffFactor C) (p : ReferenceSamplingPlane) : ℂ :=
  (referenceAdaptedFrequencyCutoff C p : ℂ) * F.residue p

/-- Smoothness is preserved by the prescribed adapted cutoff. -/
theorem ReferenceCutoffFactor.multiplier_contDiff (C : AdaptedCutoffConvention)
    (F : ReferenceCutoffFactor C) : ContDiff ℝ ∞ (F.multiplier C) := by
  have hcut : ContDiff ℝ ∞ (referenceAdaptedFrequencyCutoff C) := by
    unfold referenceAdaptedFrequencyCutoff adaptedDispersionCutoff
    exact C.chi_gevreyTwo.1.comp (by fun_prop)
  exact (Complex.ofRealCLM.contDiff.comp hcut).mul F.smooth

/-- The prescribed cutoff gives compact support for every smooth regulated residue. -/
theorem ReferenceCutoffFactor.multiplier_hasCompactSupport (C : AdaptedCutoffConvention)
    (F : ReferenceCutoffFactor C) : HasCompactSupport (F.multiplier C) := by
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _)
    (referenceAdaptedFrequencyCutoff_support C F.residue)

/-- The actual adapted reference spectral multiplier, as a Schwartz function. -/
noncomputable def ReferenceCutoffFactor.spectrum (C : AdaptedCutoffConvention)
    (F : ReferenceCutoffFactor C) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  (F.multiplier_hasCompactSupport C).toSchwartzMap (F.multiplier_contDiff C)

/-- The support estimate is proved from the cutoff and Euclidean inverse norm. -/
theorem ReferenceCutoffFactor.spectrum_support (C : AdaptedCutoffConvention)
    (F : ReferenceCutoffFactor C) :
    Function.support (F.spectrum C) ⊆ Metric.closedBall 0
      (referencePhysicalSupportRadius C / (2 * Real.pi)) :=
  referenceAdaptedFrequencyCutoff_support C F.residue

/-- Per-original-vertex Poisson summation with the manuscript's adapted cutoff and its
single no-alias condition (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). It applies at every perturbative order;
only the number of incident lines, at most four, enters the bound. -/
theorem allOrderReferenceSampling_poissonSummation
    (C : AdaptedCutoffConvention) (f : ReferenceCutoffFactor C)
    (fs : List (ReferenceCutoffFactor C))
    (hsmall : 8 * C.s0.1 * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ <
      2 * Real.pi) (hdegree : fs.length + 1 ≤ 4) :
    let F := f.spectrum C
    let Fs := fs.map (fun g => g.spectrum C)
    Function.support (referenceVertexSpectrum F Fs) ⊆
      Metric.closedBall 0 (4 * referencePhysicalSupportRadius C / (2 * Real.pi)) ∧
    (∀ z : Fin 2 → ℤ, z ≠ 0 →
      referenceVertexSpectrum F Fs (referenceLatticePoint z) = 0) ∧
    Summable (fun z : Fin 2 → ℤ => referenceVertexAmplitude F Fs (referenceLatticePoint z)) ∧
    (∑' z : Fin 2 → ℤ, referenceVertexAmplitude F Fs (referenceLatticePoint z)) =
      ∫ x : ReferenceSamplingPlane, referenceVertexAmplitude F Fs x := by
  have hsmall' := referenceAdapted_noAliasCondition C hsmall
  apply referenceVertex_sampling_of_support _ _ (referencePhysicalSupportRadius C)
    hsmall'.1 hsmall'.2 (by simpa using hdegree) (f.spectrum_support C)
  intro g hg
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hg
  exact g.spectrum_support C

/-- Finite external Taylor jets satisfy the same exact sampling identity with the same
smallness condition, independently of the jet order (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem allOrderReferenceSampling_adaptedTaylorJet
    (C : AdaptedCutoffConvention) (f : ReferenceCutoffFactor C)
    (fs : List (ReferenceCutoffFactor C))
    (hsmall : 8 * C.s0.1 * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ <
      2 * Real.pi) (hdegree : fs.length + 1 ≤ 4)
    (vs : List ReferenceSamplingPlane) :
    let J := referenceSpectralJet
      (referenceVertexSpectrum (f.spectrum C) (fs.map (fun g => g.spectrum C))) vs
    Summable (fun z : Fin 2 → ℤ => 𝓕 J (referenceLatticePoint z)) ∧
    (∑' z : Fin 2 → ℤ, 𝓕 J (referenceLatticePoint z)) = ∫ x : ReferenceSamplingPlane, 𝓕 J x := by
  have hsmall' := referenceAdapted_noAliasCondition C hsmall
  apply referenceVertexTaylorJet_sampling _ _ (referencePhysicalSupportRadius C)
    hsmall'.1 hsmall'.2 (by simpa using hdegree) (f.spectrum_support C) _ vs
  intro g hg
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hg
  exact g.spectrum_support C

end TiltedIsing.Impl.RG

/-!
## `lem:all-order-reference-sampling#poisson-summation`

```lean
theorem allOrderReferenceSampling_poissonSummation
 (C: AdaptedCutoffConvention) (f: ReferenceCutoffFactor C)
 (fs: List (ReferenceCutoffFactor C))
 (hsmall: 8 * C.s0.1 * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ <
 2 * Real.pi) (hdegree: fs.length + 1 ≤ 4):
 let F := f.spectrum C
 let Fs := fs.map (fun g => g.spectrum C)
 Function.support (referenceVertexSpectrum F Fs) ⊆
 Metric.closedBall 0 (4 * referencePhysicalSupportRadius C / (2 * Real.pi)) ∧
 (∀ z: Fin 2 → ℤ, z ≠ 0 →
 referenceVertexSpectrum F Fs (referenceLatticePoint z) = 0) ∧
 Summable (fun z: Fin 2 → ℤ => referenceVertexAmplitude F Fs (referenceLatticePoint z)) ∧
 (∑' z: Fin 2 → ℤ, referenceVertexAmplitude F Fs (referenceLatticePoint z)) =
 ∫ x: ReferenceSamplingPlane, referenceVertexAmplitude F Fs x
```

* Adapted initial cutoff χ(Aq/s₀): `C` and `ReferenceCutoffFactor.multiplier`; its
 Fourier multiplier is the actual product of this cutoff with its smooth residue.
* Positive infrared cutoff: residues are smooth, as in the source's Schwartz sentence
 the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]. `referenceLinearFactor` constructs the actual regulated 1/L₊ and 1/L₋
 propagators; `withPositionShift_fourier` and `withPositionDerivative_fourier`
 identify endpoint translations and derivative marks. These constructions require no
 support or Schwartz bounds as hypotheses.
* Every fixed-order contraction graph, each original vertex: `f, fs` is its local list
 of incident propagators after the other endpoint positions are fixed. The theorem is
 universal in this list, so the number of other vertices is unrestricted and absent
 from its constants and hypotheses.
* Local quartic and quadratic endpoints: `hdegree: fs.length + 1 ≤ 4`.
* 8s₀‖A⁻¹‖ < 2π: `hsmall`, using the Euclidean continuous linear equivalence
 `referenceEuclideanA C`; no sup-norm substitute is used.
* R = 2s₀‖A⁻¹‖: definition `referencePhysicalSupportRadius C`.
* Fourier support in radius 4R: first conjunct; division by 2π converts physical
 quasi-momenta to Mathlib's cycles-per-unit Fourier convention.
* No nonzero reciprocal-lattice terms: second conjunct, at every `referenceLatticePoint z`.
* Exact replacement of each vertex-position lattice sum by its continuum integral:
 fourth conjunct. The actual amplitude is the product of Fourier-transformed incident
 multipliers (`referenceVertexAmplitude`), identified with the Fourier transform of
 their convolution by `referenceVertexAmplitude_eq_fourier`.
* No assigned-value `tsum`: the third conjunct proves absolute-convergence-derived
 summability. The stronger norm-summability lemma is `referenceSchwartz_lattice_norm_summable`.
* Arbitrary finite external Taylor jets: `allOrderReferenceSampling_adaptedTaylorJet`
 and the exact position-polynomial identity `referenceSpectralJet_fourier_cons`.
* Recursive Taylor localization, scalar normalization division, and equality of summed
 analytic functions are not claimed here: they belong to the deferred
 `#recursive-localization` and parent lemma, as instructed.
-/
