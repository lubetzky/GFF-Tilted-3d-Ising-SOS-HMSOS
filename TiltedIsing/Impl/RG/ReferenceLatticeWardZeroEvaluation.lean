-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardEvaluation
public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroTransfer
import Mathlib.Tactic

/-! # Evaluation of the general-lattice zero-transfer series -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- At finite cutoff, the zero-transfer coefficients sum to the volume-normalized
connected interacting insertion, under convergence of the reciprocal partition series. -/
theorem referenceLatticeWardZeroTransfer_hasSum_of_inverse (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (ω : Bool)
    (hInv : PowerSeriesEval.AbsConv
      (referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeDatum χ B hB N)
        (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne'
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
        (referenceLatticeZeroTransferSources ω) ∅)⁻¹ (P.bareQuartic : ℂ)) :
    let D := referenceLatticeDatum χ B hB N
    let W := referenceLatticeGMT20WardInsertion P χ B hB N
    let X := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 0)
    let Y := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 1)
    W 1 ≠ 0 ∧
    HasSum (fun r => referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r *
        (P.bareQuartic : ℂ) ^ r)
      (D.volume * (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2)) := by
  intro D W X Y
  have h := referenceLatticeCarrierWardConnected_hasSum_of_inverse P D
    (referenceLatticePeriodicMomentum B) (referenceLatticeVolume B)
    (referenceLatticeVolume_pos B hB).ne' (referenceLatticeZeroTransferSources ω) hInv
  refine ⟨h.1, ?_⟩
  convert h.2.mul_left D.volume using 1
  ext r
  simp only [referenceLatticeWardZeroTransferCoefficient]
  ring
  rfl

/-- A limit of the zero-transfer Taylor sums gives the UV limit of the actual
connected insertion when the reciprocal partition series converges eventually. -/
theorem referenceLatticeWardZeroTransfer_tendsto_of_series (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (z : ℂ)
    (hInv : ∀ᶠ N : ℕ in Filter.atTop, PowerSeriesEval.AbsConv
      (referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeDatum χ B hB N)
        (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne'
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
        (referenceLatticeZeroTransferSources ω) ∅)⁻¹ (P.bareQuartic : ℂ))
    (hsum : Filter.Tendsto (fun N : ℕ => ∑' r,
      referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r * (P.bareQuartic : ℂ) ^ r)
      Filter.atTop (nhds z)) :
    Filter.Tendsto (fun N : ℕ =>
      let D := referenceLatticeDatum χ B hB N
      let W := referenceLatticeGMT20WardInsertion P χ B hB N
      let X := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 0)
      let Y := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 1)
      D.volume * (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2)) Filter.atTop (nhds z) := by
  apply hsum.congr'
  filter_upwards [hInv] with N hN
  exact (referenceLatticeWardZeroTransfer_hasSum_of_inverse P χ B hB N ω hN).2.tsum_eq

end TiltedIsing.Impl.RG
