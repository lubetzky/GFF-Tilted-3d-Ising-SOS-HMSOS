-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowMomentumSelection
public import TiltedIsing.Impl.RG.JetKernelFirstJetFourier
public import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Tactic

/-! # Smooth spectral probes inside the actual low carrier
 These probes have an honest finite spectral
measure supported in the low ball. Their values, including every jet,
are normalized inverse Fourier kernels. They are intended for the
pointwise reconstruction implication.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The Euclidean low ball is compact also in product coordinates. -/
theorem jetMomentumBall_isCompact (R : ℝ) :
    IsCompact {k : ℝ × ℝ | momentumNorm k ≤ R} := by
  have hh := (isCompact_closedBall (0 : ℂ) R).image
    (show Continuous (fun q : ℂ => (q.re, q.im)) by fun_prop)
  convert hh using 1
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hk
    exact ⟨⟨k.1, k.2⟩, (jetComplexCoordinates_norm k).trans_le hk, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    simpa only [← jetComplexCoordinates_norm, Complex.eta] using hq

/-- Finite positive measure on the entire signed low ball. -/
@[expose] noncomputable def jetMomentumBallMeasure (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).restrict {k | momentumNorm k ≤ R}

instance jetMomentumBallMeasure_finite (R : ℝ) : IsFiniteMeasure (jetMomentumBallMeasure R) := by
  apply isFiniteMeasure_restrict.mpr
  exact (jetMomentumBall_isCompact R).measure_lt_top.ne

/-- The low ball is measurable. -/
theorem jetMomentumBall_measurableSet (R : ℝ) :
    MeasurableSet {k : ℝ × ℝ | momentumNorm k ≤ R} :=
  (jetMomentumBall_isCompact R).isClosed.measurableSet

/-- The signed inverse chart is continuous. -/
theorem jetUnsignedCoordinates_continuous (α : Fin 4) :
    Continuous (jetUnsignedCoordinates α) := by
  have he : jetUnsignedCoordinates α = fun k : ℝ × ℝ =>
      (jetLabelSign α * k.1 : ℂ) + (jetLabelSign α * k.2 : ℂ) * Complex.I := by
    funext k
    apply Complex.ext <;> simp [jetUnsignedCoordinates]
  rw [he]
  fun_prop

/-- A smooth multiplier supported in the low ball defines a low function
with the source's normalized Fourier measure. -/
@[expose] noncomputable def JetLowFunction.ofSmoothDensity
    (R : ℝ) (α : Fin 4) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    JetLowFunction R α where
  spectralMeasure := Measure.map (jetUnsignedCoordinates α) (jetMomentumBallMeasure R)
  finite := by infer_instance
  density q := (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * f (jetSignedCoordinates α q)
  density_integrable := by
    have hu : Measurable (jetUnsignedCoordinates α) := by
      exact (jetUnsignedCoordinates_continuous α).measurable
    have hd : Continuous (fun q : ℂ =>
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * f (jetSignedCoordinates α q)) :=
      continuous_const.mul (hf.continuous.comp (by fun_prop [jetSignedCoordinates]))
    apply (integrable_map_measure hd.aestronglyMeasurable hu.aemeasurable).mpr
    simp only [Function.comp_def, jetSigned_unsignedCoordinates]
    exact (hf.continuous.continuousOn.integrableOn_compact (jetMomentumBall_isCompact R)).const_mul _
  support := by
    have hu : Measurable (jetUnsignedCoordinates α) := by
      exact (jetUnsignedCoordinates_continuous α).measurable
    rw [ae_map_iff hu.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    filter_upwards [ae_restrict_mem (jetMomentumBall_measurableSet R)] with q hq
    simpa only [jetUnsignedCoordinates_norm] using hq

/-- Every actual jet of a smooth spectral probe is the inverse Fourier
kernel of the corresponding polynomial times the original density. -/
theorem JetLowFunction.ofSmoothDensity_jet_value
    (R : ℝ) (α : Fin 4) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ k, R < momentumNorm k → f k = 0)
    (m : JetMultiIndex) (x : ℂ) :
    ((ofSmoothDensity R α f hf).jet m).value x =
      shellInverseFourierInterpolation (fun k => f k * jetDerivativePolynomial m k)
        (x.re, x.im) := by
  rw [jet_value_eq_integral_phase]
  change (∫ q, Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) *
    (jetLegMultiplier α m (q.re, q.im) *
      ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * f (jetSignedCoordinates α q)))
    ∂Measure.map (jetUnsignedCoordinates α) (jetMomentumBallMeasure R)) = _
  have hc : Continuous (fun q : ℂ =>
      Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) *
        (jetLegMultiplier α m (q.re, q.im) *
          ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * f (jetSignedCoordinates α q)))) := by
    apply Continuous.mul
    · fun_prop
    · exact ((jetLegMultiplier_contDiff α m).continuous.comp (by fun_prop)).mul
        (continuous_const.mul (hf.continuous.comp (by fun_prop [jetSignedCoordinates])))
  rw [integral_map (jetUnsignedCoordinates_continuous α).measurable.aemeasurable
    hc.aestronglyMeasurable]
  have he (k : ℝ × ℝ) :
      Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ (jetUnsignedCoordinates α k) x : ℝ) : ℂ)) *
        (jetLegMultiplier α m ((jetUnsignedCoordinates α k).re, (jetUnsignedCoordinates α k).im) *
          ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * f (jetSignedCoordinates α (jetUnsignedCoordinates α k)))) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ((f k * jetDerivativePolynomial m k) *
          Complex.exp (Complex.I * (momentumPairing k (x.re, x.im) : ℂ))) := by
    rw [← jetSignedCoordinates_pairing, jetSigned_unsignedCoordinates,
      ← jetDerivativePolynomial_signed, jetSigned_unsignedCoordinates]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  unfold shellInverseFourierInterpolation
  simp only [Complex.real_smul, Complex.ofReal_inv]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro k hk
  rw [hsupp k (lt_of_not_ge hk), zero_mul, zero_mul]

end TiltedIsing.Impl.RG
