-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroEvaluation
public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicInverseBound
import Mathlib.Tactic

/-! # Dominated convergence for the zero-transfer Ward series -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- Geometric coefficient bounds for a normalized partition series imply
absolute convergence of its reciprocal in a definite disc. -/
theorem referenceLattice_normalizedSeries_inv_absConv_of_geometric_bound
    (F : PowerSeries ℂ) (D : ℝ) (hD : 0 ≤ D)
    (h0 : PowerSeries.constantCoeff F = 1)
    (hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ D ^ n)
    (z : ℂ) (hz : 2 * D * ‖z‖ < 1) :
    PowerSeriesEval.AbsConv F⁻¹ z := by
  have hq : 0 ≤ 2 * D * ‖z‖ := by positivity
  have hs : Summable (fun n : ℕ => (2 * D * ‖z‖) ^ n) :=
    summable_geometric_of_lt_one hq hz
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _) 
  intro n
  rw [norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (referenceLattice_normalizedSeries_inv_coeff_bound F D hD h0 hF n) (pow_nonneg (norm_nonneg _) n)

/-- A geometric bound on the finite-cutoff coefficients permits the ultraviolet
limit to pass through the coupling series. -/
theorem referenceLatticeWardZeroTransfer_tendsto_of_geometric_bound
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool)
    (b : ℕ → ℂ) (C c : ℝ) (_hC : 0 ≤ C) (hc : 0 ≤ c)
    (hsmall : c * |P.bareQuartic| < 1)
    (hlim : ∀ r, Tendsto (fun N : ℕ =>
      referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r) atTop (𝓝 (b r)))
    (hbound : ∀ᶠ N : ℕ in atTop, ∀ r,
      ‖referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r‖ ≤ C * c ^ r)
    (hInv : ∀ᶠ N : ℕ in atTop, PowerSeriesEval.AbsConv
      (referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeDatum χ B hB N)
        (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne'
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
        (referenceLatticeZeroTransferSources ω) ∅)⁻¹ (P.bareQuartic : ℂ)) :
    Tendsto (fun N : ℕ =>
      let D := referenceLatticeDatum χ B hB N
      let W := referenceLatticeGMT20WardInsertion P χ B hB N
      let X := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 0)
      let Y := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 1)
      D.volume * (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2)) atTop
      (𝓝 (∑' r, b r * (P.bareQuartic : ℂ) ^ r)) := by
  have hq : 0 ≤ c * |P.bareQuartic| := mul_nonneg hc (abs_nonneg _)
  have hs : Summable (fun r : ℕ => C * (c * |P.bareQuartic|) ^ r) :=
    (summable_geometric_of_lt_one hq hsmall).mul_left C
  have hl (r : ℕ) : Tendsto (fun N : ℕ =>
      referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r *
        (P.bareQuartic : ℂ) ^ r) atTop (𝓝 (b r * (P.bareQuartic : ℂ) ^ r)) :=
    (hlim r).mul_const _
  have hb : ∀ᶠ N : ℕ in atTop, ∀ r,
      ‖referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r *
        (P.bareQuartic : ℂ) ^ r‖ ≤ C * (c * |P.bareQuartic|) ^ r := by
    filter_upwards [hbound] with N hN r
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact (mul_le_mul_of_nonneg_right (hN r) (pow_nonneg (abs_nonneg _) r)).trans_eq (by ring)
  exact referenceLatticeWardZeroTransfer_tendsto_of_series P χ B hB ω _ hInv
    (tendsto_tsum_of_dominated_convergence hs hl hb)

end TiltedIsing.Impl.RG
