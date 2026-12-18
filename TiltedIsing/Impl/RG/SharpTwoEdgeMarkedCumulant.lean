-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdge
public import TiltedIsing.Impl.RG.SmoothSourceScalarExtraction
import Mathlib.Tactic

/-! # Marked shell comparison on the two-edge cumulant

§5.7.2 [`sec:height-covariance`]. The two-source derivative and the order-two physical
edge cumulant have the same normalization. A splitting of that specific
derivative by marked shells gives the geometric remainder on the law.
-/

public section

open Metric
open scoped Topology

namespace TiltedIsing.Impl.RG

variable {ν : TiltedIsing.Impl.Transfer.StationaryErgodicLozengeLaw}

/-- Apply the marked shell bound to the actual two-source coefficient
of the finite-support source functional in the bulk response carrier.
The constant is uniform over the source support and marked edge tuple. -/
theorem sharpTwoEdgeCumulant_of_markedDerivativeComparison
    (B : CoefficientRgBulkSourceResponseData ν)
    {rate κ c A : ℝ} (hκ : 0 ≤ κ) (hRate : 2 + κ ≤ rate)
    (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Finset CoefficientRgEdge) (edge : Fin 2 → CoefficientRgEdge)
        (he : ∀ i, edge i ∈ F) (R : ℝ), 0 ≤ R →
      ∀ (reference : ℂ) (marked : ℕ → ℂ),
        (iteratedFDeriv ℂ 2 (B.sourceFunctional F).limit 0
          (fun i => Pi.single ⟨edge i, he i⟩ (1 : ℂ)) = reference + ∑' j, marked j) →
        (∀ j, ‖marked j‖ ≤ A * dyadicSourceTerm rate c R j) →
        ‖(coefficientRgEdgeCumulant ν 2 edge : ℂ) - reference‖ ≤
          C * (1 + R) ^ (-(2 + κ)) := by
  classical
  obtain ⟨C, hC, hSum⟩ := sharpTwoEdgeComparisonRemainder_pointwise_of_shellBound hκ hRate hc hA
  refine ⟨C, hC, fun F edge he R hR reference marked hSplit hMarked => ?_⟩
  rw [B.cumulant_eq 2 (by decide) edge,
    B.coefficient_is_source_derivative F 2 (by decide) edge he, hSplit, add_sub_cancel_left]
  exact (hSum R hR marked hMarked).2

/-- Compare the actual physical and reference scale readouts, with a
fixed ultraviolet mark and all infrared marks included. The splitting
of the two-source derivative follows from the two analytic truncations. -/
theorem sharpTwoEdgeCumulant_of_scalarShellComparison
    (B : CoefficientRgBulkSourceResponseData ν)
    {rate κ c A Auv : ℝ} (hκ : 0 ≤ κ) (hRate : 2 + κ ≤ rate)
    (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F G : Finset CoefficientRgEdge) (R : CoefficientRgFiniteSourceFunctional G)
      (edge : Fin 2 → CoefficientRgEdge) (he : ∀ i, edge i ∈ F)
      (w : Fin 2 → CoefficientRgFiniteSource G) (distance : ℝ), 0 ≤ distance →
      let S := B.sourceFunctional F
      let v (i : Fin 2) := Pi.single ⟨edge i, he i⟩ (1 : ℂ)
      (∀ J, AnalyticOnNhd ℂ
        (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) (ball 0 S.smallerRadius)) →
      (∀ J, AnalyticOnNhd ℂ
        (coefficientRgSourceTruncation G R.ultraviolet R.scaleTerm J) (ball 0 R.smallerRadius)) →
      ‖iteratedFDeriv ℂ 2 S.ultraviolet 0 v - iteratedFDeriv ℂ 2 R.ultraviolet 0 w‖ ≤
        Auv * (1 + distance) ^ (-(2 + κ)) →
      (∀ j, ‖iteratedFDeriv ℂ 2 (S.scaleTerm j) 0 v -
        iteratedFDeriv ℂ 2 (R.scaleTerm j) 0 w‖ ≤ A * dyadicSourceTerm rate c distance j) →
      ‖(coefficientRgEdgeCumulant ν 2 edge : ℂ) - iteratedFDeriv ℂ 2 R.limit 0 w‖ ≤
        (Auv + C) * (1 + distance) ^ (-(2 + κ)) := by
  classical
  obtain ⟨C, hC, hShell⟩ := sharpTwoEdgeComparisonRemainder_pointwise_of_shellBound hκ hRate hc hA
  refine ⟨C, hC, ?_⟩
  intro F G R edge he w distance hd S v hS hR hUV hMarks
  let Δ j := iteratedFDeriv ℂ 2 (S.scaleTerm j) 0 v -
    iteratedFDeriv ℂ 2 (R.scaleTerm j) 0 w
  obtain ⟨hSum, hBound⟩ := hShell distance hd Δ hMarks
  rw [B.cumulant_eq 2 (by decide) edge,
    B.coefficient_is_source_derivative F 2 (by decide) edge he]
  change ‖iteratedFDeriv ℂ 2 S.limit 0 v - iteratedFDeriv ℂ 2 R.limit 0 w‖ ≤ _
  rw [coefficientRgSourceDerivative_sub_eq_of_summable_shells S R hS hR 2 v w hSum.of_norm,
    add_mul]
  exact (norm_add_le _ _).trans (add_le_add hUV hBound)

end TiltedIsing.Impl.RG
