-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic

/-!
# Degree-four reference vertices

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]: multiplication at an original local vertex corresponds to convolution
of its incident Fourier multipliers. The support radius grows with the vertex degree,
not the total perturbative order. Frequencies here use Mathlib's cycles-per-unit convention;
physical quasi-momenta are 2π times these frequencies.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped SchwartzMap FourierTransform Convolution Pointwise

/-- Euclidean positions/frequencies for the reference sampling argument (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
abbrev ReferenceSamplingPlane := EuclideanSpace ℝ (Fin 2)

/-- Recursive convolution of a nonempty list of incident spectral multipliers
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). An isolated vertex is excluded: connected contraction graphs have
at least one incident line at every position that is summed. -/
noncomputable def referenceVertexSpectrum :
    𝓢(ReferenceSamplingPlane, ℂ) → List (𝓢(ReferenceSamplingPlane, ℂ)) →
      𝓢(ReferenceSamplingPlane, ℂ)
  | f, [] => f
  | f, g :: gs => SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f
      (referenceVertexSpectrum g gs)

/-- Convolution adds the radii of closed Fourier-support balls. -/
theorem referenceSpectrum_convolution_support
    (f g : 𝓢(ReferenceSamplingPlane, ℂ)) (r s : ℝ)
    (hf : Function.support f ⊆ Metric.closedBall 0 r)
    (hg : Function.support g ⊆ Metric.closedBall 0 s) :
    Function.support (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) ⊆
      Metric.closedBall 0 (r + s) := by
  intro x hx
  have hsub := convolution_support f g
  have hx' : x ∈ Function.support f + Function.support g := hsub hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  have ha' : ‖a‖ ≤ r := by simpa using hf ha
  have hb' : ‖b‖ ≤ s := by simpa using hg hb
  exact (norm_add_le _ _).trans (add_le_add ha' hb')
where
  convolution_support (f g : 𝓢(ReferenceSamplingPlane, ℂ)) :
      Function.support (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) ⊆
        Function.support f + Function.support g := by
    have heq : (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g :
        ReferenceSamplingPlane → ℂ) =
        (f : ReferenceSamplingPlane → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (g : ReferenceSamplingPlane → ℂ) := by
      funext x
      exact SchwartzMap.convolution_apply _ _ _ _
    rw [heq]
    exact support_convolution_subset _

/-- At a vertex with d incident lines the spectral radius is at most dR,
independently of how many other vertices occur in the graph. -/
theorem referenceVertexSpectrum_support (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (fs : List (𝓢(ReferenceSamplingPlane, ℂ))) (R : ℝ)
    (hf : Function.support f ⊆ Metric.closedBall 0 R)
    (hfs : ∀ g ∈ fs, Function.support g ⊆ Metric.closedBall 0 R) :
    Function.support (referenceVertexSpectrum f fs) ⊆
      Metric.closedBall 0 ((fs.length + 1 : ℕ) * R) := by
  induction fs generalizing f with
  | nil => simpa [referenceVertexSpectrum] using hf
  | cons g gs ih =>
    have hg := hfs g (by simp)
    have hgs : ∀ k ∈ gs, Function.support k ⊆ Metric.closedBall 0 R :=
      fun k hk => hfs k (by simp [hk])
    have h := referenceSpectrum_convolution_support f (referenceVertexSpectrum g gs)
      R ((gs.length + 1 : ℕ) * R) hf (ih g hg hgs)
    have heq : R + ((gs.length + 1 : ℕ) : ℝ) * R =
        (( (g :: gs).length + 1 : ℕ) : ℝ) * R := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [referenceVertexSpectrum, heq] using h

/-- A nonzero reciprocal-lattice vector has Euclidean length at least one in
cycles-per-unit coordinates, that is at least 2π in physical coordinates. -/
theorem referenceReciprocal_norm_ge_one (z : Fin 2 → ℤ) (hz : z ≠ 0) :
    1 ≤ ‖(WithLp.toLp 2 (fun i => (z i : ℝ)) : ReferenceSamplingPlane)‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hi' : (1 : ℝ) ≤ |(z i : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hi)
  exact hi'.trans (by simpa using
    (PiLp.norm_apply_le (WithLp.toLp 2 (fun i => (z i : ℝ))) i))

/-- The degree-four support bound excludes every nonzero reciprocal vector at every
original vertex (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). The physical hypothesis is 4R < 2π;
the dimensionless support radius is R/(2π). -/
theorem referenceVertexSpectrum_noAlias
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) (fs : List (𝓢(ReferenceSamplingPlane, ℂ)))
    (R : ℝ) (hR : 0 ≤ R) (hsmall : 4 * R < 2 * Real.pi)
    (hdegree : fs.length + 1 ≤ 4)
    (hf : Function.support f ⊆ Metric.closedBall 0 (R / (2 * Real.pi)))
    (hfs : ∀ g ∈ fs,
      Function.support g ⊆ Metric.closedBall 0 (R / (2 * Real.pi))) :
    ∀ z : Fin 2 → ℤ, z ≠ 0 →
      referenceVertexSpectrum f fs (WithLp.toLp 2 (fun i => (z i : ℝ))) = 0 := by
  intro z hz
  by_contra h
  have hs := referenceVertexSpectrum_support f fs (R / (2 * Real.pi)) hf hfs h
  have hu : ‖(WithLp.toLp 2 (fun i => (z i : ℝ)) : ReferenceSamplingPlane)‖ ≤
      (fs.length + 1 : ℕ) * (R / (2 * Real.pi)) := by simpa using hs
  have hd : ((fs.length + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hdegree
  have hbound : ((fs.length + 1 : ℕ) : ℝ) * (R / (2 * Real.pi)) ≤
      4 * (R / (2 * Real.pi)) := mul_le_mul_of_nonneg_right hd (by positivity)
  have hlt : 4 * (R / (2 * Real.pi)) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    exact hsmall
  have hlo := referenceReciprocal_norm_ge_one z hz
  linarith

end TiltedIsing.Impl.RG
