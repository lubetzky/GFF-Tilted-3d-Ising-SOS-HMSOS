-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.AllOrderReferenceFactorTransport
import Mathlib.Tactic

/-! # Sampling the scalar-absorbed reference shell at a vertex

The common Fourier support in the proof of Lemma 5.19 [`lem:all-order-reference-sampling`] applies to the actual field
ratio as well as to the unabsorbed linear propagator.
-/

public section
open scoped ContDiff FourierTransform
open MeasureTheory
namespace TiltedIsing.Impl.RG

private theorem referenceChi_bounds (C : AdaptedCutoffConvention) (q : ℝ × ℝ) :
    0 ≤ C.chi q ∧ C.chi q ≤ 1 := by
  constructor
  · let r := max 2 (momentumNorm q)
    have hr₀ : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
    have hr : momentumNorm (r, 0) = r := by
      simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg hr₀]
    have hz := C.chi_zero (r, 0) (by rw [hr]; exact le_max_left _ _)
    simpa only [hz] using C.chi_antitone q (r, 0) (by rw [hr]; exact le_max_right _ _)
  · have h := C.chi_antitone (0, 0) q (by simpa [momentumNorm] using momentumNorm_nonneg q)
    simpa only [C.chi_one (0, 0) (by simp [momentumNorm])] using h

private theorem referenceInnerCutoff_contDiff (C : AdaptedCutoffConvention) (s : ℝ) :
    ContDiff ℝ ∞ (referenceInnerCutoff C s) := by
  unfold referenceInnerCutoff referenceLinearMomentum
  exact C.chi_gevreyTwo.1.comp (by fun_prop)

private theorem referenceInnerCutoff_eq_adapted
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) (k : ℕ) (p : ReferenceSamplingPlane) :
    referenceInnerCutoff (D.cutoffConvention hdet) (infraredScale D.shell k) p =
      adaptedInfraredCutoff D k (referencePairCoordinates ((2 * Real.pi) • p)) := by
  rw [← (allOrderReferenceSampling_internalCutoffIdentification D hdet).2.2.2.2 k]
  simp only [referenceInnerCutoff, referenceLinearMomentum, adaptedReferenceCutoff_eq_adaptedDispersionCutoff,
    adaptedDispersionCutoff, AdaptedInfraredCutoffData.cutoffConvention, infraredScale]

private theorem referenceInnerCutoff_mul_one_sub (C : AdaptedCutoffConvention)
    {s t : ℝ} (ht : 0 < t) (hst : 2 * t ≤ s) (p : ReferenceSamplingPlane) :
    (referenceInnerCutoff C s p : ℂ) * (1 - (referenceInnerCutoff C t p : ℂ)) =
      (referenceInnerCutoff C s p : ℂ) - (referenceInnerCutoff C t p : ℂ) := by
  by_cases hz : referenceInnerCutoff C t p = 0
  · simp [hz]
  have hq : momentumNorm (referenceLinearMomentum C p) < 2 * t := by
    by_contra! h
    apply hz
    apply C.chi_zero
    rw [momentumNorm_div _ _ ht]
    exact (le_div_iff₀ ht).mpr (by linarith)
  have hs : 0 < s := by linarith
  have hone : referenceInnerCutoff C s p = 1 := by
    apply C.chi_one
    rw [momentumNorm_div _ _ hs]
    exact (div_le_one hs).mpr (hq.le.trans hst)
  simp [hone]

private theorem referenceAbsorption_nonzero (C : AdaptedCutoffConvention)
    (s z : ℝ) (hz : |z| < 1) (p : ReferenceSamplingPlane) :
    1 + (z : ℂ) * (referenceInnerCutoff C s p : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁⟩ := referenceChi_bounds C
    ((referenceLinearMomentum C p).1 / s, (referenceLinearMomentum C p).2 / s)
  change 0 ≤ referenceInnerCutoff C s p at h₀
  change referenceInnerCutoff C s p ≤ 1 at h₁
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
  have hmul := mul_le_mul_of_nonneg_right (le_abs_self (-z)) h₀
  rw [abs_neg] at hmul
  have hb := mul_le_of_le_one_right (abs_nonneg z) h₁
  linarith

/-- The absorbed shell in physical quasi-momentum, with the scalar
cutoff factor retained in the denominator. -/
@[expose] noncomputable def referenceAbsorbedCutoffFactor
    (C : AdaptedCutoffConvention) (s : ℝ) (hs : 0 < s)
    (z : ℝ) (hz : |z| < 1) (w : Fin 2) : ReferenceCutoffFactor C :=
  (referenceLinearFactor C (s / 2) (half_pos hs) w).withMultiplier
    (fun p => (((1 + z) * referenceInnerCutoff C s p /
      (1 + z * referenceInnerCutoff C s p) : ℝ) : ℂ)) (by
    have hχ := referenceInnerCutoff_contDiff C s
    have hn : ContDiff ℝ ∞ (fun p : ReferenceSamplingPlane =>
        (1 + z) * referenceInnerCutoff C s p) := contDiff_const.mul hχ
    have hd : ContDiff ℝ ∞ (fun p : ReferenceSamplingPlane =>
        1 + z * referenceInnerCutoff C s p) := contDiff_const.add (contDiff_const.mul hχ)
    apply Complex.ofRealCLM.contDiff.comp (hn.div hd ?_)
    intro p h
    exact referenceAbsorption_nonzero C s z hz p (by exact_mod_cast h))

private theorem referenceOuter_mul_inner (C : AdaptedCutoffConvention)
    {s : ℝ} (hs : 0 < s) (hscale : 2 * s ≤ C.s0.val)
    (p : ReferenceSamplingPlane) :
    (referenceAdaptedFrequencyCutoff C p : ℂ) * (referenceInnerCutoff C s p : ℂ) =
      (referenceInnerCutoff C s p : ℂ) := by
  have he : referenceAdaptedFrequencyCutoff C p = referenceInnerCutoff C C.s0.val p := by
    simp [referenceAdaptedFrequencyCutoff, referenceInnerCutoff, referenceLinearMomentum,
      adaptedDispersionCutoff]
  rw [he]
  have h := referenceInnerCutoff_mul_one_sub C hs hscale p
  linear_combination -h

theorem criticalReferenceSampling_scale_pos (D : AdaptedInfraredCutoffData) (k : ℕ) :
    0 < infraredScale D.shell k :=
  div_pos D.shell.dStar.property (by positivity)

/-- A signed Wick line, before endpoint shifts and derivative marks,
in the outer spectral carrier used by the Poisson theorem. -/
@[expose] noncomputable def criticalReferenceSamplingFactor
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1) (w : Fin 2) (k : ℕ) :
    ReferenceCutoffFactor (D.cutoffConvention hdet) :=
  match k with
  | 0 => referenceLinearFactor _ (infraredScale D.shell 1)
      (criticalReferenceSampling_scale_pos D 1) w
  | k + 1 => referenceAbsorbedCutoffFactor _ (infraredScale D.shell (k + 1))
      (criticalReferenceSampling_scale_pos D (k + 1)) (z (k + 1)) (hz (k + 1)) w

set_option backward.isDefEq.respectTransparency false in
/-- At every causal prefix the sampling factor is exactly the shell
integrated by the canonical reference recursion. -/
theorem criticalReferenceSamplingFactor_multiplier
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    (w : Fin 2) (k : ℕ) (p : ReferenceSamplingPlane) :
    let d := criticalHalfCutoff D
    (criticalReferenceSamplingFactor D hdet z hz w k).multiplier (D.cutoffConvention hdet) p =
      criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D 0) true)
        z (criticalCumulativeNormalization z) true k w (referencePairCoordinates ((2 * Real.pi) • p)) := by
  dsimp only
  rw [criticalCausalShells_eq_outer D z _ hz₀ rfl]
  let C := D.cutoffConvention hdet
  let q := referencePairCoordinates ((2 * Real.pi) • p)
  have hden := referenceLinearDenominator_eq_linearDispersion D hdet w p
  have hinner (j : ℕ) := referenceInnerCutoff_eq_adapted D hdet j p
  cases k with
  | zero =>
    have hscale : 2 * infraredScale D.shell 1 ≤ C.s0.val := by
      simp [C, AdaptedInfraredCutoffData.cutoffConvention, infraredScale] <;> linarith
    simp only [criticalReferenceSamplingFactor]
    rw [referenceLinearFactor_multiplier_eq_cutoffDifference _ _ _ hscale,
      referenceAdaptedFrequencyCutoff_eq_adaptedInfraredCutoff D hdet, hinner 1, hden]
    simp [jetWickAdaptedRunningMultiplier, hz₀, adaptedInfraredShellCutoff]
  | succ k =>
    let s := infraredScale D.shell (k + 1)
    have hs : 0 < s := criticalReferenceSampling_scale_pos D (k + 1)
    have hscale : 2 * s ≤ C.s0.val := by
      change 2 * (D.shell.dStar.val / (2 : ℝ) ^ (k + 1)) ≤ D.shell.dStar.val
      rw [pow_succ]
      have hp : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hd : 0 < D.shell.dStar.val := D.shell.dStar.property
      have hden : 0 < (2 : ℝ) ^ k * 2 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hden]
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hp)]
    have he : s / 2 = infraredScale D.shell (k + 2) := by
      rw [infraredScale_succ]
    let x : ℂ := referenceInnerCutoff C s p
    let y : ℂ := referenceInnerCutoff C (s / 2) p
    let L := referenceLinearDenominator C w p
    let u : ℂ := z (k + 1)
    let O : ℂ := referenceAdaptedFrequencyCutoff C p
    have hO : O * x = x := referenceOuter_mul_inner C hs hscale p
    have hxy : x * (1 - y) = x - y :=
      referenceInnerCutoff_mul_one_sub C (half_pos hs) (by linarith) p
    have hnx : x = (adaptedInfraredCutoff D (k + 1) q : ℂ) := congrArg Complex.ofReal (hinner (k + 1))
    have hny : y = (adaptedInfraredCutoff D (k + 2) q : ℂ) := by
      dsimp only [y]
      rw [he, hinner]
    change O * ((((1 + z (k + 1)) * referenceInnerCutoff C s p /
      (1 + z (k + 1) * referenceInnerCutoff C s p) : ℝ) : ℂ) * ((1 - y) / L)) = _
    push_cast
    simp only [jetWickAdaptedRunningMultiplier, ite_true, adaptedInfraredShellCutoff,
      Complex.ofReal_sub]
    rw [← hnx, ← hny, ← hden]
    change O * (((1 + u) * x / (1 + u * x)) * ((1 - y) / L)) =
      (1 + u) * ((x - y) / ((1 + u * x) * L))
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (O * x) * (1 - y) * ((1 + u) * (L⁻¹ * (1 + u * x)⁻¹)) := by ring
      _ = _ := by rw [hO, hxy]; ring

/-- The shell and endpoint data of a propagator incident to a fixed
original vertex. The other endpoint is fixed while applying Poisson. -/
structure CriticalReferenceIncidentLine where
  shell : ℕ
  flavor : Fin 2
  reversed : Bool
  otherEndpoint : ReferenceSamplingPlane
  derivatives : List ReferenceSamplingPlane

/-- Put the incident line in the spectral carrier of the outer chart. -/
noncomputable def CriticalReferenceIncidentLine.factor
    (e : CriticalReferenceIncidentLine) (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1) : ReferenceCutoffFactor (D.cutoffConvention hdet) :=
  let f := criticalReferenceSamplingFactor D hdet z hz e.flavor e.shell
  let g := if e.reversed then f.reverseMomentum else f
  e.derivatives.foldl ReferenceCutoffFactor.withPositionDerivative
    (g.withPositionShift e.otherEndpoint)

/-- Poisson transport at an original vertex of the actual causal
absorbed-shell expansion, with shifted endpoints and derivative labels.
The premise limiting the valence is independent of perturbative order. -/
theorem criticalReference_vertexSampling
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1)
    (e : CriticalReferenceIncidentLine) (es : List CriticalReferenceIncidentLine)
    (hsmall : 8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi) (hdegree : es.length + 1 ≤ 4) :
    let C := D.cutoffConvention hdet
    let f := fun l : CriticalReferenceIncidentLine => (l.factor D hdet z hz).spectrum C
    let A := referenceVertexAmplitude (f e) (es.map f)
    Summable (fun z : Fin 2 → ℤ => A (referenceLatticePoint z)) ∧
      (∑' z : Fin 2 → ℤ, A (referenceLatticePoint z)) =
        ∫ x : ReferenceSamplingPlane, A x := by
  intro C f A
  have h := (allOrderReferenceSampling_poissonSummation C (e.factor D hdet z hz)
    (es.map fun l => l.factor D hdet z hz) hsmall (by simpa only [List.length_map] using hdegree)).2.2
  simpa only [List.map_map, Function.comp_def] using h

end TiltedIsing.Impl.RG
