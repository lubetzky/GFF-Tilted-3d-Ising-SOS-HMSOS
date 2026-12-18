-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFirstJetFourier
public import TiltedIsing.Impl.RG.JetKernelFirstFourierPairing
import Mathlib.Tactic

/-!
# Summation by parts for arbitrary summable first low functions

Summation by parts, §5.4.1 [`sec:infrared-scales`]. No smooth-density restriction
is made on either spectral measure. The exact white/black multiplier
cancellation is applied inside the spectral integral.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Lattice values are the integral of the signed angular character. -/
theorem JetLowFunction.latticeValue_eq_character_integral {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℤ × ℤ) :
    φ.latticeValue x = ∫ q, renormalizedLatticeCharacter (jetSignedCoordinates α q) x *
      φ.density q ∂φ.spectralMeasure := by
  rw [latticeValue, φ.value_eq_integral_phase]
  apply integral_congr_ae
  filter_upwards with q
  rw [← jetSignedCoordinates_pairing]
  rfl

/-- The white low field has negative unsigned momentum. -/
theorem jetSignedCoordinates_white_neg (w : Fin 2) (q : ℂ) :
    -(jetSignedCoordinates (jetWhiteLabel w) q) = (q.re, q.im) := by
  fin_cases w <;> simp [jetSignedCoordinates, jetLabelSign, jetWhiteLabel]

/-- A first derivative polynomial is the literal coordinate multiplier. -/
theorem jetDerivativePolynomial_unit (e : Fin 2) (q : ℝ × ℝ) :
    jetDerivativePolynomial (JetMultiIndex.unit e) q =
      Complex.I * (jetMomentumCoordinate q e : ℂ) := by
  fin_cases e <;> simp [jetDerivativePolynomial, JetMultiIndex.unit, jetMomentumCoordinate]

/-- Summation by parts on the actual low-function carrier: the sum of a
product derivative is zero, with convergence included in `HasSum`.
The first low field and its differentiated lattice values are summable;
the other low field may have any finite spectral measure. -/
theorem JetLowFunction.summationByParts
    {R : ℝ} (w : Fin 2) (φ : JetLowFunction R (jetBlackLabel w))
    (ψ : JetLowFunction R (jetWhiteLabel w)) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖)) (e : Fin 2)
    (hφe : Summable (fun x : ℤ × ℤ => ‖(φ.jet (JetMultiIndex.unit e)).latticeValue x‖)) :
    HasSum (fun x : ℤ × ℤ =>
      (φ.jet (JetMultiIndex.unit e)).latticeValue x * ψ.latticeValue x +
        φ.latticeValue x * (ψ.jet (JetMultiIndex.unit e)).latticeValue x) 0 := by
  let Q := jetSignedCoordinates (jetWhiteLabel w)
  have hQ : Measurable Q := by
    unfold Q jetSignedCoordinates
    fun_prop
  have h1 := jetFirstFourier_measure_pairing
    (φ.jet (JetMultiIndex.unit e)).latticeValue hφe Q hQ
    ψ.spectralMeasure ψ.density ψ.density_integrable
  simp only [Q, ← ψ.latticeValue_eq_character_integral] at h1
  have h2 := jetFirstFourier_measure_pairing φ.latticeValue hφ Q hQ
    (ψ.jet (JetMultiIndex.unit e)).spectralMeasure
    (ψ.jet (JetMultiIndex.unit e)).density (ψ.jet (JetMultiIndex.unit e)).density_integrable
  simp only [Q, ← (ψ.jet (JetMultiIndex.unit e)).latticeValue_eq_character_integral] at h2
  simp only [ψ.jet_spectralMeasure, ψ.jet_density] at h2
  have hgi : Integrable (fun q : ℂ =>
      jetLegMultiplier (jetWhiteLabel w) (JetMultiIndex.unit e) (q.re, q.im) * ψ.density q)
      ψ.spectralMeasure := by
    have hi : Integrable (ψ.jet (JetMultiIndex.unit e)).density ψ.spectralMeasure := by
      simpa only [ψ.jet_spectralMeasure] using (ψ.jet (JetMultiIndex.unit e)).density_integrable
    apply hi.congr
    filter_upwards with q
    exact ψ.jet_density (JetMultiIndex.unit e) q
  have hi1 := jetLatticeFourier_integrable_mul
    (φ.jet (JetMultiIndex.unit e)).latticeValue hφe (fun q => -Q q) hQ.neg
      ψ.spectralMeasure ψ.density ψ.density_integrable
  have hi2 := jetLatticeFourier_integrable_mul φ.latticeValue hφ (fun q => -Q q) hQ.neg
      ψ.spectralMeasure _ hgi
  have he :
      (∫ q, jetLatticeFourier (φ.jet (JetMultiIndex.unit e)).latticeValue (-Q q) *
        ψ.density q ∂ψ.spectralMeasure) +
      (∫ q, jetLatticeFourier φ.latticeValue (-Q q) *
        (jetLegMultiplier (jetWhiteLabel w) (JetMultiIndex.unit e) (q.re, q.im) *
          ψ.density q) ∂ψ.spectralMeasure) = 0 := by
    rw [← integral_add hi1 hi2]
    apply integral_eq_zero_of_ae
    filter_upwards [ψ.support] with q hq
    have hc : ‖-Q q‖ ≤ Real.pi := by
      rw [norm_neg]
      exact (jetSignedCoordinates_norm_le (jetWhiteLabel w) q).trans (hq.trans hRπ.le)
    rw [φ.jet_latticeFourier hR hRπ hφ (JetMultiIndex.unit e) (-Q q) hc]
    simp only [Q, jetSignedCoordinates_white_neg, jetDerivativePolynomial_unit,
      jetLegMultiplier_white_unit]
    change _ = (0 : ℂ)
    ring
  have hh := h1.add h2
  rwa [he] at hh

end TiltedIsing.Impl.RG
