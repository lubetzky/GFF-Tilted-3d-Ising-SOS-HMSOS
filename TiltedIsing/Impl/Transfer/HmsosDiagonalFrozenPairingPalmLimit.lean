-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDiagonalFrozenPairingShift
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmFiniteVector

/-! # Palm limits for frozen finite-cell pairings

The scalar frozen pairings are finite sums of lattice height coordinates. Their directly
expanded covariance second moments give the microscopic shift bounds needed by the finite-vector
Palm decorrelation theorem (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers
open scoped ContDiff NNReal

/-- Bounded-Lipschitz observables of a finite family of frozen cell pairings have the same Palm
limit as their unconditioned limit. Each scalar shift input is the finite scalar covariance
estimate, rather than a realization of a vector-valued residual integral. -/
theorem hmsosDiagonalFrozenFiniteVectorPalmMean_tendsto_to_limit
    (L : StationaryErgodicLozengeLaw) [IsProbabilityMeasure L.measure]
    (hMix : HmsosMixingLozengeLaw L) (m : ℕ)
    (F : Fin m → DiagonalPoint → ℝ)
    (hF : ∀ i, Continuous (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0)
    (R : Fin m → ℕ)
    (hR : ∀ i t, t ∈ tsupport (F i) → ‖t‖ ≤ (R i : ℝ))
    (C : ℝ≥0) (Ψ : (Fin m → ℝ) → ℝ) (hΨ : LipschitzWith C Ψ)
    (B : ℝ) (hB : 0 ≤ B) (hΨbound : ∀ x, |Ψ x| ≤ B)
    (ν : ℝ)
    (hlimit : Tendsto (fun n => ergodicCorrectionFieldMean
      (coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorL2 L m
          (fun i => hmsosDiagonalFrozenTestPairingL2 L
            ⟨n + 1, Nat.succ_pos n⟩ (F i) (R i))))) atTop (𝓝 ν)) :
    Tendsto (fun n => coordinateChangePalmRootConditionalMean L
      (coordinateChangeFiniteVectorObservable L C Ψ hΨ
        (coordinateChangeFiniteVectorL2 L m
          (fun i => hmsosDiagonalFrozenTestPairingL2 L
            ⟨n + 1, Nat.succ_pos n⟩ (F i) (R i))))) atTop (𝓝 ν) := by
  let X : ℕ → Lp (Fin m → ℝ) 2 L.measure := fun n =>
    coordinateChangeFiniteVectorL2 L m
      (fun i => hmsosDiagonalFrozenTestPairingL2 L
        ⟨n + 1, Nat.succ_pos n⟩ (F i) (R i))
  have hcoord (z : HexCoord) (i : Fin m) : Tendsto
      (fun n => ‖Lp.compMeasurePreserving (liftShift z)
          (coordinateChangeLiftShift_measurePreserving L z)
          (hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩
            (F i) (R i)) -
        hmsosDiagonalFrozenTestPairingL2 L ⟨n + 1, Nat.succ_pos n⟩
          (F i) (R i)‖) atTop (𝓝 0) := by
    exact (hmsosDiagonalFrozenTestPairingL2_shift_tendstoInMeasure
      L hMix (F i) (hF i) (hcompact i) (hzero i) (R i) (hR i) z).2
  have hshift (z : HexCoord) : Tendsto
      (fun n => ‖coordinateChangeFiniteVectorShift L z (X n) - X n‖)
      atTop (𝓝 0) := by
    simpa [X, coordinateChangeFiniteVectorL2] using
      coordinateChangeFiniteVectorShift_tendsto_zero_of_components L z
        (fun n i => hmsosDiagonalFrozenTestPairingL2 L
          ⟨n + 1, Nat.succ_pos n⟩ (F i) (R i)) (hcoord z)
  let Y : ℕ → Lp ℝ 2 L.measure := fun n =>
    coordinateChangeFiniteVectorObservable L C Ψ hΨ (X n)
  have hdiff := coordinateChangePalmFiniteVectorConditionalMean_tendsto
    L m X C Ψ hΨ (2 * B) (by positivity)
    (fun n => coordinateChangeFiniteVectorObservable_norm_le_of_bounded
      L C Ψ hΨ B hB hΨbound (X n))
    (by simpa [X, coordinateChangeFiniteVectorL2] using hshift (1, 0))
    (by simpa [X, coordinateChangeFiniteVectorL2] using hshift (0, 1))
  have hdecomp : (fun n => coordinateChangePalmRootConditionalMean L (Y n)) =
      fun n => (coordinateChangePalmRootConditionalMean L (Y n) -
        ergodicCorrectionFieldMean (Y n)) + ergodicCorrectionFieldMean (Y n) := by
    funext n
    ring
  rw [hdecomp]
  simpa [X, Y] using hdiff.add hlimit

end TiltedIsing.Impl.Transfer

end
