-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier
import TiltedIsing.Impl.Reference.PlaneHistoryDilation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCenterRouting
import Mathlib.Tactic

/-! # Inversion of the signed plane histories at the window ratio -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Spatial inversion of a placed line has the odd propagator sign and
one further sign for each derivative on either endpoint. -/
theorem nativeSquarePlanarPlacementCovarianceAtRatio_inversion
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) (i k : Fin q) :
    nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (fun h => -u h) (fun h => -v h)
        d e i k =
      ((-1 : ℂ) ^ ((d i).length + 1)) * ((-1 : ℂ) ^ (e k).length) *
        nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e i k := by
  by_cases h : χ i = ψ k
  · rw [nativeSquarePlanarPlacementCovarianceAtRatio_apply_of_eq D z j hz _ _ _ _ _ _ _ _ h,
      nativeSquarePlanarPlacementCovarianceAtRatio_apply_of_eq D z j hz _ _ _ _ _ _ _ _ h]
    have hx : (packet7InitialRadius D / 2)⁻¹ • (-u i - -v k) =
        -((packet7InitialRadius D / 2)⁻¹ • (u i - v k)) := by
      rw [← smul_neg]
      congr 1
      abel
    rw [hx, shellInverseFourierInterpolation_planeLineMultAtRatio_neg]
    have hlen :
        (d i).count 0 + (e k).count 0 + ((d i).count 1 + (e k).count 1) + 1 =
          ((d i).length + 1) + (e k).length := by
      rw [← list_count_fin_two (d i), ← list_count_fin_two (e k)]
      omega
    rw [hlen, pow_add]
    ring
  · simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, h, ite_false,
      mul_zero]

/-- A complete signed BBF history acquires the product of the inversion
signs of its contracted occurrences, including the residual determinant. -/
theorem planeHistoryDensityAtRatio_inversion
    {r q t : ℕ} {f src : Fin (r + 1) → ℕ}
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) :
    let a (i : Fin q) := (-1 : ℂ) ^ ((dirs (pick (.inl i)).1 (pick (.inl i)).2).length + 1)
    let b (k : Fin q) := (-1 : ℂ) ^ (dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2).length
    planeHistoryDensityAtRatio D z j A pick χ ψ dirs S H (fun i l => -P i l) =
      ((∏ i, a i) * ∏ k, b k) * planeHistoryDensityAtRatio D z j A pick χ ψ dirs S H P := by
  intro a b
  let C := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (placedBlack pick P)
    (placedWhite pick P) (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
    (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
  change nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (fun h => -placedBlack pick P h)
      (fun h => -placedWhite pick P h) (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)) S H =
    _ * nativePositionHistoryDensity A C S H
  rw [show nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (fun h => -placedBlack pick P h)
      (fun h => -placedWhite pick P h) (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2) =
        Matrix.of (fun i k => a i * b k * C i k) by
      ext i k
      exact nativeSquarePlanarPlacementCovarianceAtRatio_inversion D z j hz χ ψ _ _ _ _ i k]
  exact nativePositionHistoryDensity_occurrenceFactors A C S H a b

end TiltedIsing.Impl.Reference.Packet7R1
