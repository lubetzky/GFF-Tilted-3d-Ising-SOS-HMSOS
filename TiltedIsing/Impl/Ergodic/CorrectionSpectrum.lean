-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.CorrectionField
public import TiltedIsing.Impl.Ergodic.SpectralBessel
public import TiltedIsing.Impl.Transfer.SobolevTail
import Mathlib.Tactic

/-!
# Spatial spectra of the stationary correction field

The coefficient and energy identifications for §6.2 [`sec:transfer-criteria`].
The spectral convergence helper is conditional on scalar spatial modes, so is
not the rectangle Dirichlet-basis source declaration.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl

/-- Strong measurability of the Hilbert-valued cell field. Its range is countable,
even when the underlying Hilbert space is not separable (§6.2 [`sec:transfer-criteria`]). -/
theorem stronglyMeasurable_correctionOrbit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H)
    (k : ℕ+) (r : H) : StronglyMeasurable (ergodicCorrectionOrbitVector A k r) := by
  have hcell : Measurable (ergodicCorrectionCell k) := by
    fun_prop [ergodicCorrectionCell, Int.measurable_floor]
  exact (StronglyMeasurable.of_discrete (f := fun x : ℤ × ℤ => A.shift x r)).comp_measurable hcell

/-- On a finite-volume window the cell field is spatially square integrable,
by stationarity (§6.2 [`sec:transfer-criteria`]). -/
theorem memLp_correctionOrbit_restrict {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H)
    (k : ℕ+) (r : H) (U : Set (ℝ × ℝ))
    (hU : ergodicCorrectionPlaneVolume U < ∞) :
    MemLp (ergodicCorrectionOrbitVector A k r) 2
      (ergodicCorrectionPlaneVolume.restrict U) := by
  letI : IsFiniteMeasure (ergodicCorrectionPlaneVolume.restrict U) :=
    ⟨by simpa using hU⟩
  apply MemLp.of_bound (stronglyMeasurable_correctionOrbit A k r).aestronglyMeasurable ‖r‖
  exact .of_forall fun u => by simp [ergodicCorrectionOrbitVector]

/-- Stationarity gives exactly volume times variance for the spatial second moment
of the centered field, as at §6.2 [`sec:transfer-criteria`]. -/
theorem integral_correctionOrbit_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H)
    (k : ℕ+) (r : H) (U : Set (ℝ × ℝ)) :
    (∫ u in U, ‖ergodicCorrectionOrbitVector A k r u‖ ^ 2
      ∂ergodicCorrectionPlaneVolume) =
      (ergodicCorrectionPlaneVolume U).toReal * ‖r‖ ^ 2 := by
  simp [ergodicCorrectionOrbitVector, Measure.real, Measure.restrict_apply_univ]

/-- Extending a spatial mode by zero identifies its Bochner coefficient on the window
with the tested stationary field (§6.2 [`sec:transfer-criteria`]). -/
theorem spatialModeCoefficient_correctionOrbit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ErgodicShiftSystem H)
    (k : ℕ+) (r : H) (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    (e : ℝ × ℝ → ℝ) :
    spatialModeCoefficient (ergodicCorrectionPlaneVolume.restrict U)
      (ergodicCorrectionOrbitVector A k r) e =
      ergodicCorrectionPairing A k (U.indicator e) r := by
  rw [spatialModeCoefficient, ergodicCorrectionPairing]
  rw [← integral_indicator hU]
  congr 1
  ext u
  by_cases hu : u ∈ U <;> simp [hu]

/-- Each coefficient energy of the actual centered ergodic field tends to zero,
for any zero-extended integrable spatial mode (§6.2 [`sec:transfer-criteria`]). -/
theorem correctionField_modeEnergy_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    {e : ℝ × ℝ → ℝ} (he : IntegrableOn e U ergodicCorrectionPlaneVolume) :
    Tendsto (fun k : ℕ+ => ‖spatialModeCoefficient
      (ergodicCorrectionPlaneVolume.restrict U)
      (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
      e‖ ^ 2) atTop (𝓝 0) := by
  have hc := ergodicCorrectionField_tendsto_zero_of_integrable A R₀ ((integrable_indicator_iff hU).2 he)
  have ht := hc.norm.pow 2
  simpa [ergodicCorrectionFieldPairing,
    spatialModeCoefficient_correctionOrbit A.koopmanSystem _ _ U hU e] using ht

/-- The coefficient energies of the actual correction field have uniformly bounded total
mass: volume times the variance of the original random variable (§6.2 [`sec:transfer-criteria`]). -/
theorem correctionField_modeEnergy_summable_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : Set (ℝ × ℝ))
    (hU : ergodicCorrectionPlaneVolume U < ∞)
    (e : ℕ → ℝ × ℝ → ℝ)
    (he : ∀ j, MemLp (e j) 2 (ergodicCorrectionPlaneVolume.restrict U))
    (horth : ∀ i j, (∫ u in U, e i u * e j u ∂ergodicCorrectionPlaneVolume) =
      if i = j then 1 else 0) (k : ℕ+) :
    Summable (fun j => ‖spatialModeCoefficient
      (ergodicCorrectionPlaneVolume.restrict U)
      (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
      (e j)‖ ^ 2) ∧
    (∑' j, ‖spatialModeCoefficient (ergodicCorrectionPlaneVolume.restrict U)
      (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
      (e j)‖ ^ 2) ≤
      (ergodicCorrectionPlaneVolume U).toReal * ‖ergodicCorrectionFieldCenter R₀‖ ^ 2 := by
  obtain ⟨hsum, hle⟩ := spatialModeCoefficient_summable_le _
    (memLp_correctionOrbit_restrict A.koopmanSystem k _ U hU) e he horth
  exact ⟨hsum, (integral_correctionOrbit_norm_sq A.koopmanSystem k _ U) ▸ hle⟩

/-- The spectral tail argument applied to the actual stationary ergodic field.
This helper retains the spatial-mode inputs explicitly; constructing the Dirichlet sine
basis on a rectangle remains separate from this field-level identification. -/
theorem correctionField_spectralEnergy_tendsto_zero_of_modes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ErgodicCorrectionFieldAction Ω μ) (R₀ : Lp ℝ 2 μ)
    (U : Set (ℝ × ℝ)) (hUm : MeasurableSet U)
    (hU : ergodicCorrectionPlaneVolume U < ∞)
    (e : ℕ → ℝ × ℝ → ℝ)
    (he : ∀ j, MemLp (e j) 2 (ergodicCorrectionPlaneVolume.restrict U))
    (horth : ∀ i j, (∫ u in U, e i u * e j u ∂ergodicCorrectionPlaneVolume) =
      if i = j then 1 else 0)
    (eigenvalue : ℕ → ℝ) (hpos : ∀ j, 0 ≤ eigenvalue j)
    (hmono : Monotone eigenvalue) (hinfty : Tendsto eigenvalue atTop atTop)
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun k : ℕ+ => ∑' j, (1 + eigenvalue j) ^ (-s) *
      ‖spatialModeCoefficient (ergodicCorrectionPlaneVolume.restrict U)
        (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
        (e j)‖ ^ 2) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (ergodicCorrectionPlaneVolume.restrict U) :=
    ⟨by simpa using hU⟩
  obtain ⟨hw, hwm, hwt⟩ := Transfer.negativeSobolevWeight_properties
    eigenvalue hpos hmono hinfty s hs
  apply Transfer.spectralEnergy_tendsto_zero _ _
    ((ergodicCorrectionPlaneVolume U).toReal * ‖ergodicCorrectionFieldCenter R₀‖ ^ 2)
    (fun _ _ => sq_nonneg _)
    (fun k => (correctionField_modeEnergy_summable_le A R₀ U hU e he horth k).1)
    (fun k => (correctionField_modeEnergy_summable_le A R₀ U hU e he horth k).2)
    (fun j => correctionField_modeEnergy_tendsto_zero A R₀ U hUm
      ((he j).integrable (by norm_num))) hw hwm hwt


/-- The field spectral argument also applies when the chosen enumeration is not ordered,
provided its eigenvalues have an increasing divergent lower bound. -/
theorem correctionField_spectralEnergy_tendsto_zero_of_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ErgodicCorrectionFieldAction Ω μ) (R₀ : Lp ℝ 2 μ)
    (U : Set (ℝ × ℝ)) (hUm : MeasurableSet U)
    (hU : ergodicCorrectionPlaneVolume U < ∞)
    (e : ℕ → ℝ × ℝ → ℝ)
    (he : ∀ j, MemLp (e j) 2 (ergodicCorrectionPlaneVolume.restrict U))
    (horth : ∀ i j, (∫ u in U, e i u * e j u ∂ergodicCorrectionPlaneVolume) =
      if i = j then 1 else 0)
    (eigenvalue lowerBound : ℕ → ℝ) (hpos : ∀ j, 0 ≤ lowerBound j)
    (hmono : Monotone lowerBound) (hinfty : Tendsto lowerBound atTop atTop)
    (hle : ∀ j, lowerBound j ≤ eigenvalue j) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun k : ℕ+ => ∑' j, (1 + eigenvalue j) ^ (-s) *
      ‖spatialModeCoefficient (ergodicCorrectionPlaneVolume.restrict U)
        (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
        (e j)‖ ^ 2) atTop (𝓝 0) := by
  let a := fun (k : ℕ+) j => ‖spatialModeCoefficient
    (ergodicCorrectionPlaneVolume.restrict U)
    (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
    (e j)‖ ^ 2
  have ha (k : ℕ+) : Summable (a k) :=
    (correctionField_modeEnergy_summable_le A R₀ U hU e he horth k).1
  have hw (j : ℕ) : (1 + eigenvalue j) ^ (-s) ≤ (1 + lowerBound j) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hpos j]) (by linarith [hle j]) (by linarith)
  have hwb (j : ℕ) : (1 + lowerBound j) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hpos j]) (by linarith)
  have hsum (k : ℕ+) : Summable (fun j => (1 + lowerBound j) ^ (-s) * a k j) :=
    Summable.of_nonneg_of_le (fun j =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hpos j]) _) (sq_nonneg _))
      (fun j => by simpa using mul_le_mul_of_nonneg_right (hwb j) (sq_nonneg _)) (ha k)
  have hsum' (k : ℕ+) : Summable (fun j => (1 + eigenvalue j) ^ (-s) * a k j) :=
    Summable.of_nonneg_of_le (fun j =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hpos j, hle j]) _) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)) (hsum k)
  apply squeeze_zero (fun _ => tsum_nonneg fun j =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hpos j, hle j]) _) (sq_nonneg _))
    (fun k => (hsum' k).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)) (hsum k))
  exact correctionField_spectralEnergy_tendsto_zero_of_modes A R₀ U hUm hU
    e he horth lowerBound hpos hmono hinfty s hs

end TiltedIsing.Impl

