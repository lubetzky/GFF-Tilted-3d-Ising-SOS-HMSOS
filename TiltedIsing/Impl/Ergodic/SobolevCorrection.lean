-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.CorrectionRectangle
public import TiltedIsing.Impl.Ergodic.ProductSineCompleteness
public import TiltedIsing.Impl.Ergodic.RectangleEigenfunctions
public import TiltedIsing.Impl.Ergodic.SpectralExpectation
import Mathlib.Tactic

/-!
# Ergodic corrections vanish in negative Sobolev norm

The source statements `prop:physical-height-transfer#sobolev-tail` (§6.2 [`sec:transfer-criteria`])
and the proof of Proposition 6.6 [`prop:physical-height-transfer`] (§6.2 [`sec:transfer-criteria`]).
The complete explicit Dirichlet sine basis is constructed in
`ProductSineCompleteness`; the spectral norm is its weighted coefficient sum.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators ContDiff ENNReal

namespace TiltedIsing.Impl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


/-- The field's Hilbert-space mean is its ordinary expectation. -/
theorem ergodicCorrectionFieldMean_eq_integral (R₀ : Lp ℝ 2 μ) :
    ergodicCorrectionFieldMean R₀ = ∫ sample, R₀ sample ∂μ := by
  rw [ergodicCorrectionFieldMean, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))]
    with sample hsample
  simp [hsample]

/-- Centering subtracts the actual scalar expectation almost surely. -/
theorem ergodicCorrectionFieldCenter_coe (R₀ : Lp ℝ 2 μ) :
    ergodicCorrectionFieldCenter R₀ =ᵐ[μ] (fun sample => R₀ sample - ∫ η, R₀ η ∂μ) := by
  unfold ergodicCorrectionFieldCenter
  filter_upwards [Lp.coeFn_sub R₀
      (ergodicCorrectionFieldMean R₀ • Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)),
    Lp.coeFn_smul (ergodicCorrectionFieldMean R₀) (Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))] with sample hsub hsm hc
  calc
    _ = R₀ sample -
        (ergodicCorrectionFieldMean R₀ • Lp.const (p := (2 : ℝ≥0∞)) μ (1 : ℝ)) sample := hsub
    _ = _ := by rw [hsm]; simp [hc, ergodicCorrectionFieldMean_eq_integral]

/-- At each fixed spatial point the orbit field is the source's literal
`R_{⌊ku⌋} - E R₀` as an equality of random variables (§6.2 [`sec:transfer-criteria`]). -/
theorem correctionOrbit_coe (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (k : ℕ+) (u : ℝ × ℝ) :
    ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀) u =ᵐ[μ]
      (fun sample => R₀ (A.shift (ergodicCorrectionCell k u) sample) - ∫ η, R₀ η ∂μ) := by
  change (A.koopman (ergodicCorrectionCell k u) (ergodicCorrectionFieldCenter R₀)) =ᵐ[μ] _
  rw [ErgodicCorrectionFieldAction.koopman_apply]
  exact (Lp.coeFn_compMeasurePreserving _ (A.measurePreserving _)).trans
    ((A.measurePreserving _).quasiMeasurePreserving.ae_eq_comp
      (ergodicCorrectionFieldCenter_coe R₀))

/-- The actual centered stationary field's rectangle sine coefficient, as an `L²(Ω)`
random variable. The spatial field is `R₀ ∘ S^{⌊ku⌋} − E R₀`; §6.2 [`sec:transfer-criteria`]. -/
noncomputable def correctionRectangleMode (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : CorrectionRectangle) (k : ℕ+) (j : ℕ) : Lp ℝ 2 μ :=
  spatialModeCoefficient U.measure
    (ergodicCorrectionOrbitVector A.koopmanSystem k (ergodicCorrectionFieldCenter R₀))
    (U.sineMode (Nat.unpair j))

/-- The mode coefficient is the already proved field pairing with the actual sine
function extended by zero outside the rectangle, as at §6.2 [`sec:transfer-criteria`]. -/
theorem correctionRectangleMode_eq_pairing (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : CorrectionRectangle) (k : ℕ+) (j : ℕ) :
    correctionRectangleMode A R₀ U k j =
      ergodicCorrectionFieldPairing A k (U.window.indicator (U.sineMode (Nat.unpair j))) R₀ := by
  exact spatialModeCoefficient_correctionOrbit A.koopmanSystem k _ U.window
    U.measurableSet_window (U.sineMode (Nat.unpair j))

/-- Squared `H^{-s}(U)` norm of the rescaled centered field, in the complete explicit
Dirichlet sine eigenbasis. This is precisely the spectral convention for §6.2 [`sec:transfer-criteria`].
The coefficient random variables are defined by Bochner integration in `L²(Ω)`;
`correctionSobolevSquaredNorm_integrable` proves this series converges almost surely. -/
noncomputable def correctionSobolevSquaredNorm (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : CorrectionRectangle) (s : ℝ) (k : ℕ+) (sample : Ω) : ℝ :=
  ∑' j : ℕ, (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
    (correctionRectangleMode A R₀ U k j sample) ^ 2

private theorem correctionRectangleMode_energy_summable
    (A : ErgodicCorrectionFieldAction Ω μ) (R₀ : Lp ℝ 2 μ)
    (U : CorrectionRectangle) (s : ℝ) (hs : 0 < s) (k : ℕ+) :
    Summable (fun j => (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
      ‖correctionRectangleMode A R₀ U k j‖ ^ 2) := by
  have hsum := (correctionField_modeEnergy_summable_le A R₀ U.window
    (by simp [ergodicCorrectionPlaneVolume, U.volume_window])
    (fun j => U.sineMode (Nat.unpair j)) (fun j => U.memLp_sineMode (Nat.unpair j))
    (fun i j => by
      have hi : Nat.unpair i = Nat.unpair j ↔ i = j := Nat.pairEquiv.symm.injective.eq_iff
      simpa only [CorrectionRectangle.measure, ergodicCorrectionPlaneVolume, hi] using
        U.integral_sineMode_mul (Nat.unpair i) (Nat.unpair j)) k).1
  apply Summable.of_nonneg_of_le (fun j =>
    mul_nonneg (Real.rpow_nonneg (by linarith [U.eigenvalue_pos (Nat.unpair j)]) _)
      (sq_nonneg _)) (fun j => ?_) hsum
  have hw : (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [U.eigenvalue_pos (Nat.unpair j)])
      (by linarith)
  simpa [correctionRectangleMode, CorrectionRectangle.measure, ergodicCorrectionPlaneVolume] using
    mul_le_mul_of_nonneg_right hw (sq_nonneg ‖correctionRectangleMode A R₀ U k j‖)

/-- The squared spectral norm is integrable and its defining nonnegative series is
summable almost surely. Thus no divergent-series default value enters the norm or its
expectation (§6.2 [`sec:transfer-criteria`]). -/
theorem correctionSobolevSquaredNorm_integrable (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : CorrectionRectangle) (s : ℝ) (hs : 0 < s) (k : ℕ+) :
    (∀ᵐ sample ∂μ, Summable (fun j : ℕ => (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
      (correctionRectangleMode A R₀ U k j sample) ^ 2)) ∧
    Integrable (correctionSobolevSquaredNorm A R₀ U s k) μ ∧
    (∫ sample, correctionSobolevSquaredNorm A R₀ U s k sample ∂μ) =
      correctionRectangleSineEnergy A R₀ U s k := by
  have hfi (j : ℕ) : Integrable (fun sample => (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
      (correctionRectangleMode A R₀ U k j sample) ^ 2) μ :=
    (Lp.memLp (correctionRectangleMode A R₀ U k j)).integrable_sq.const_mul _
  have heq (j : ℕ) : (∫ sample, (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
      (correctionRectangleMode A R₀ U k j sample) ^ 2 ∂μ) =
      (1 + U.eigenvalue (Nat.unpair j)) ^ (-s) *
        ‖correctionRectangleMode A R₀ U k j‖ ^ 2 := by
    rw [integral_const_mul, integral_sq_Lp_real]
  obtain ⟨hsum, hint, hexp⟩ := nonnegative_spectral_series_expectation μ _
    (fun j sample => mul_nonneg
      (Real.rpow_nonneg (by linarith [U.eigenvalue_pos (Nat.unpair j)]) _) (sq_nonneg _)) hfi (by
      simp_rw [heq]
      exact correctionRectangleMode_energy_summable A R₀ U s hs k)
  refine ⟨hsum, hint, ?_⟩
  simp_rw [heq] at hexp
  exact hexp

/-- `prop:physical-height-transfer#sobolev-tail`, §6.2 [`sec:transfer-criteria`]: the expected squared
`H^{-s}(U)` norm of the actual rescaled centered stationary ergodic field tends to zero
on every bounded rectangle, for every positive order. The spectral norm uses the complete
explicit Dirichlet sine eigenbasis `CorrectionRectangle.sineBasis`. -/
theorem ergodicCorrection_sobolevTail (A : ErgodicCorrectionFieldAction Ω μ)
    (R₀ : Lp ℝ 2 μ) (U : CorrectionRectangle) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun k : ℕ+ => ∫ sample, correctionSobolevSquaredNorm A R₀ U s k sample ∂μ)
      atTop (𝓝 0) := by
  have heq (k : ℕ+) := (correctionSobolevSquaredNorm_integrable A R₀ U s hs k).2.2
  simpa only [heq] using correctionRectangleSineEnergy_tendsto_zero A R₀ U s hs

/-- The proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.2 [`sec:transfer-criteria`]: both smooth-test `L²` convergence and
local negative Sobolev `L²` convergence of a stationary ergodic finite-second-moment
correction after centering and rescaling. -/
theorem ergodicCorrectionNode (A : ErgodicCorrectionFieldAction Ω μ) (R₀ : Lp ℝ 2 μ) :
    (∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun k : ℕ+ => ergodicCorrectionFieldPairing A k f R₀) atTop (𝓝 0)) ∧
    (∀ U : CorrectionRectangle, ∀ s : ℝ, 0 < s →
      Tendsto (fun k : ℕ+ => ∫ sample, correctionSobolevSquaredNorm A R₀ U s k sample ∂μ)
        atTop (𝓝 0)) := by
  exact ⟨fun _ hf hc => ergodicCorrectionField_tendsto_zero A R₀ hf hc,
    fun U s hs => ergodicCorrection_sobolevTail A R₀ U s hs⟩

end TiltedIsing.Impl
