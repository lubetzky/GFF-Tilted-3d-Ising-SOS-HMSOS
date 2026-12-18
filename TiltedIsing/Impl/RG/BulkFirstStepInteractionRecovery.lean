-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalSlowLimit
public import TiltedIsing.Impl.RG.BulkFirstStepInteractionIdentity
import Mathlib.Tactic

/-! # Remaining-field recovery for the interaction window

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The input family is the complete canonical family used
by the delivered first-integration nodes, not an arbitrary finite list.
Removing the remaining-field window reconstructs its original Gaussian
exponential. The matching/gauge identification is a subsequent step.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Slow integration reconstructs the actual original whole-window
insertion. The input window and the remaining-field exhaustion window
are independent. The result applies to all source and interaction
coefficients, not just the one-edge tests. -/
theorem firstBulkInteractionWindowGaussian_slow_tendsto
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) :
    let e := firstSourceInteractionWindowInputEmbedding L T J window
    let input := firstSourceFiniteInputMap J ∘ e
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    Tendsto (fun U : Finset (ℤ × ℤ) =>
      gaussianCovarianceFunctional
        (Matrix.of (fun i j => firstIntegrationSlowKernel D
          (firstBulkSlowOutputSites U j-firstBulkSlowOutputSites U i)))
        (firstSourceInteractionWindowGaussianExponential L T D ζ.toFun D.d.1 1
          (firstBulkSlowOutputSites U) J coefficient window)) atTop
      (𝓝 (gaussianCovarianceFunctional (firstBulkPatchFreeCovariance S D.weights)
        (NormedSpace.exp (firstBulkOriginalInsertion S
          (fun i => firstSourceCombinedWord L T (input i)) (coefficient ∘ e))))) := by
  dsimp only
  exact firstBulkCommonGaussian_slow_tendsto _ _ _ D ζ hd hsep hmargin

set_option backward.isDefEq.respectTransparency false in
/-- The connected analytic branch gives the same reconstruction after
splitting off the extensive scalar. Absolute convergence is required of
the actual source cumulants, so this helper cannot select an arbitrary
logarithm or a different insertion. The source nodes discharge this
convergence condition in their small-activity regime. -/
theorem firstBulkInteractionWindowEffective_slow_tendsto_of_summable
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex)
    (hs : ∀ U : Finset (ℤ × ℤ), ∀ V,
      Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
        ‖firstSourceCombinedWindowCoefficient L T D ζ.toFun D.d.1 1
          (firstBulkSlowOutputSites U) (firstSourceFiniteInputMap J) coefficient
            (firstSourceInteractionBoundingWindow L T J window) i V‖)) :
    let e := firstSourceInteractionWindowInputEmbedding L T J window
    let input := firstSourceFiniteInputMap J ∘ e
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    Tendsto (fun U : Finset (ℤ × ℤ) =>
      gaussianCovarianceFunctional
        (Matrix.of (fun i j => firstIntegrationSlowKernel D
          (firstBulkSlowOutputSites U j-firstBulkSlowOutputSites U i)))
        (NormedSpace.exp
          (firstBulkWindowConstant L T D ζ.toFun D.d.1 1
              (firstBulkSlowOutputSites U) J coefficient window • 1 +
            firstBulkWindowPotential L T D ζ.toFun D.d.1 1
              (firstBulkSlowOutputSites U) J coefficient window))) atTop
      (𝓝 (gaussianCovarianceFunctional (firstBulkPatchFreeCovariance S D.weights)
        (NormedSpace.exp (firstBulkOriginalInsertion S
          (fun i => firstSourceCombinedWord L T (input i)) (coefficient ∘ e))))) := by
  have he (U : Finset (ℤ × ℤ)) :=
    (firstBulkWindowGaussian_identity_of_summable L T D ζ.toFun D.d.1 1
      (firstBulkSlowOutputSites U) J coefficient window (hs U)).1
  dsimp only
  simp_rw [← he]
  exact firstBulkInteractionWindowGaussian_slow_tendsto L T D ζ hd hsep hmargin J coefficient window

end TiltedIsing.Impl.RG
