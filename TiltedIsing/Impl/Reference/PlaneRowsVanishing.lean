-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchSum
import Mathlib.Tactic

/-! # Vanishing of the plane rows when the chirality matching fails

Step (b4-leaf), flavour charge conservation. The plane covariance
`nativeSquarePlanarPlacementCovariance` vanishes at a pair of black and white endpoints of different
chiralities. Hence, if no permutation of the contracted pairs matches the chiralities of the black
and white endpoints, the connected Wick sum of every placed configuration vanishes
(`planeConnectedWickSum_eq_zero_of_mismatch`), and so does the summed plane history row, a vector
measure all of whose readouts vanish (`planeHistoryRowSum_eq_zero_of_mismatch`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- If no permutation of the pairs matches the chiralities, the connected Wick sum of every placed
configuration vanishes. -/
theorem planeConnectedWickSum_eq_zero_of_mismatch
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src)
    (hmis : ∀ σ : Equiv.Perm (Fin q), ∃ i, χ (σ i) ≠ ψ i) :
    planeConnectedWickSum D g j A pick χ ψ dirs P = 0 := by
  unfold planeConnectedWickSum
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · unfold gaussianMomentCoefficient
    obtain ⟨i, hi⟩ := hmis σ
    generalize hC : nativeSquarePlanarPlacementCovariance D g j χ ψ (placedBlack pick P)
        (placedWhite pick P) (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
        (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) = C
    have h0 : C (σ i) i = 0 := by
      rw [← hC]
      simp [nativeSquarePlanarPlacementCovariance, hi]
    rw [Finset.prod_eq_zero (f := fun i => C (σ i) i) (Finset.mem_univ i) h0, mul_zero]
  · rfl

/-- If no permutation of the pairs matches the chiralities, the summed plane history row vanishes,
given the finite mass of the placed history densities. -/
theorem planeHistoryRowSum_eq_zero_of_mismatch
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hmis : ∀ σ : Equiv.Perm (Fin q), ∃ i, χ (σ i) ≠ ψ i) :
    planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor = 0 := by
  have hfinH (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H
        root χ ψ dirs keepSource anchor U factor).variation :=
    planeHistoryRow_variation_finite D g j hz A pick root χ ψ dirs keepSource anchor U factor H
      (hint H)
  have hfin : IsFiniteMeasure
      (planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor).variation := by
    refine isFiniteMeasure_of_le (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H
        root χ ψ dirs keepSource anchor U factor).variation) ?_
    · exact VectorMeasure.variation_finsetSum_le _ _
  refine VectorMeasure.ext fun S hS => ?_
  have hread := planeHistoryRowSum_readout_of_integrable D g j hz A pick root χ ψ dirs keepSource
    anchor U factor hint (S.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hS) 1
    (fun z => by by_cases hzS : z ∈ S <;> simp [hzS])
  have hW : ∀ P : PlacedBlocks f src, planeConnectedWickSum D g j A pick χ ψ dirs P = 0 :=
    fun P => planeConnectedWickSum_eq_zero_of_mismatch D g j A pick χ ψ dirs P hmis
  simp only [hW, mul_zero, integral_zero] at hread
  rw [VectorMeasure.integral_indicator_const _ hS] at hread
  simpa using hread

end

end TiltedIsing.Impl.Reference.Packet7R1
