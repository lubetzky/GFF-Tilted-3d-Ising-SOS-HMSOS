-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardPrefactorBound
import Mathlib.Tactic

/-! # Normalization of the carrier Ward source series -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- The vacuum source series has constant coefficient one for every carrier,
volume, potential sample and choice of sources. -/
theorem referenceLatticeCarrierWardTwoSourceSeries_constantCoeff_empty
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (v : (ℤ × ℤ) → ℂ)
    (J : Fin 2 → ReferenceDensityTorusSource) :
    constantCoeff (referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J ∅) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
    twoSourceEvenMoment, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]

/-- The finite Ward coefficient estimate needs only the four source bounds:
normalization of the vacuum series holds automatically. -/
theorem referenceLatticeWardZeroTransfer_finite_bound_of_source_bounds
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (A C E F D : ℝ) (hA : 1 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hs : let W := (referenceLatticeCarrierWardTwoSourceSeries P
        (referenceLatticeDatum χ B hB N) (referenceLatticeVolume B)
        (referenceLatticeVolume_pos B hB).ne'
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
        (referenceLatticeZeroTransferSources ω))
      (∀ n, ‖coeff n (W ∅)‖ ≤ A * D ^ n) ∧
      (∀ n, ‖coeff n (W Finset.univ)‖ ≤ (C / referenceLatticeVolume B) * D ^ n) ∧
      (∀ n, ‖coeff n (W {0})‖ ≤ (E / referenceLatticeVolume B) * D ^ n) ∧
      (∀ n, ‖coeff n (W {1})‖ ≤ F * D ^ n)) (n : ℕ) :
    ‖referenceLatticeWardZeroTransferCoefficient P χ B hB N ω n‖ ≤
      C * (2 * (D + 2 * (A * D))) ^ n +
      E * F * (2 * (2 * (D + D) + 2 * (2 * (A * D) + 2 * (A * D)))) ^ n := by
  apply referenceLatticeWardZeroTransfer_finite_bound_of_prefactors P χ B hB N ω
    A C E F D hA hC hE hF hD
  · exact referenceLatticeCarrierWardTwoSourceSeries_constantCoeff_empty _ _ _ _ _ _
  · exact hs

end TiltedIsing.Impl.RG
