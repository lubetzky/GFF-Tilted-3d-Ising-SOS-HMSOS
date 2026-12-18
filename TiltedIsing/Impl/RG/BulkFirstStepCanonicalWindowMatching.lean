-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepOccurrenceGraphGaussian
public import TiltedIsing.Impl.RG.BulkFirstStepInteractionRecovery
import Mathlib.Tactic

/-! # Matching recovery of the actual interaction-window Gaussian

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The common occurrence covariance, canonical thin/fat
coefficients and complete source set are the actual ones used by the
first integration. Finite coordinate coverage only represents their
original endpoints; it is not a matching-identification premise.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory
open scoped FirstSourceGaussianBanach

/-- Number of original slots in one canonical interaction-window input. -/
noncomputable abbrev FirstBulkInteractionArity
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (J : Finset FirstSourceEdge)
    (window : Finset HexVertex) (i : FirstSourceInteractionWindowIndex L T J window) : ℕ :=
  (firstSourceCombinedData L T (firstSourceFiniteInputMap J
    (firstSourceInteractionWindowInputEmbedding L T J window i))).1

/-- The original occurrence coordinates of a finite physical
representation of the canonical interaction window (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
structure FirstBulkInteractionGraphCoordinates
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (window : Finset HexVertex)
    {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord) where
  black : Fin (Fintype.card (Σ i, Fin (FirstBulkInteractionArity L T
    (firstBulkGraphSourceSet G b u) window i))) → Fin m
  white : Fin (Fintype.card (Σ i, Fin (FirstBulkInteractionArity L T
    (firstBulkGraphSourceSet G b u) window i))) → Fin m
  black_eq : ∀ j,
    let input := firstSourceFiniteInputMap (firstBulkGraphSourceSet G b u) ∘
      firstSourceInteractionWindowInputEmbedding L T (firstBulkGraphSourceSet G b u) window
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    b (black j) = (S (firstTreePatchEnum _ j).1).black (firstTreePatchEnum _ j).2
  white_eq : ∀ j,
    let input := firstSourceFiniteInputMap (firstBulkGraphSourceSet G b u) ∘
      firstSourceInteractionWindowInputEmbedding L T (firstBulkGraphSourceSet G b u) window
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    u (white j) = (S (firstTreePatchEnum _ j).1).white (firstTreePatchEnum _ j).2

set_option backward.isDefEq.respectTransparency false in
/-- The actual common-occurrence Gaussian recovers the exact matching
observable with the original admissible coefficients and physical sources.
This is a helper for the node, conditional on the weighted-bulk input, verbatim. -/
theorem firstBulkInteractionOriginalGaussian_matching_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure Dimers.PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (window : Finset HexVertex)
    {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (hP : ∀ p ∈ firstBulkInteractionPatterns window, FirstBulkGraphContainsPattern G b u p)
    (coords : FirstBulkInteractionGraphCoordinates L T window G b u) (a : WindowEdge G → ℂ) :
    let J := firstBulkGraphSourceSet G b u
    let input := firstSourceFiniteInputMap J ∘ firstSourceInteractionWindowInputEmbedding L T J window
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    let coefficient := firstSourceCombinedCoefficient Q w (fun _ => 1)
      (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) J (firstBulkGraphFreeSourceValues G b u a) ∘
        firstSourceFiniteInputMap J
    gaussianCovarianceFunctional (firstBulkPatchFreeCovariance S w)
      (NormedSpace.exp (firstBulkOriginalInsertion S
        (fun i => firstSourceCombinedWord L T (input i))
        (coefficient ∘ firstSourceInteractionWindowInputEmbedding L T J window))) =
    ∫ M, windowPatternSourceObservable G
      (firstBulkCanonicalGraphCoefficients F β ξ (firstBulkInteractionPatterns window) G b u hP)
      a (planeWindowRecord G b u M) ∂μ := by
  dsimp only
  let J := firstBulkGraphSourceSet G b u
  let input := firstSourceFiniteInputMap J ∘ firstSourceInteractionWindowInputEmbedding L T J window
  let S := fun i => (firstSourceCombinedData L T (input i)).2.2
  let coefficient := firstSourceCombinedCoefficient Q w (fun _ => 1)
    (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) J (firstBulkGraphFreeSourceValues G b u a) ∘
      firstSourceFiniteInputMap J
  have he := firstBulkOccurrenceGraphGaussian_exponential S b u w coords.black coords.white
    coords.black_eq coords.white_eq
    (firstBulkOriginalInsertion S (fun i => firstSourceCombinedWord L T (input i))
      (coefficient ∘ firstSourceInteractionWindowInputEmbedding L T J window))
  have hi : ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S (firstBulkGraphField b u))
      (firstBulkOriginalInsertion S (fun i => firstSourceCombinedWord L T (input i))
        (coefficient ∘ firstSourceInteractionWindowInputEmbedding L T J window)) =
      firstBulkOriginalPhysicalAction F β ξ w (fun _ => 1)
        (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge)
        (firstBulkInteractionPatterns window) J (firstBulkGraphFreeSourceValues G b u a)
        (firstBulkGraphField b u) := by
    rw [firstBulkOriginalInsertion_physical]
    exact firstBulkInteractionWindowAction_eq_original Q L T w (fun _ => 1)
      (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) J
      (firstBulkGraphFreeSourceValues G b u a) window (firstBulkGraphField b u)
  rw [hi] at he
  exact he.symm.trans (firstBulkCanonicalPhysicalGaussian_matching_of_weightedBulkLocalStatistics
    hbulk w μ hμ hlim F β ξ (firstBulkInteractionPatterns window) G b u hadj hP a)

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the actual remaining fields recovers the exact matching
observable for the original canonical interaction window, in the stated
small-chart regime. This helper does not assume a matching identification. -/
theorem firstBulkInteractionWindowGaussian_matching_tendsto_of_smallRadius
    (hbulk : WeightedBulkLocalStatisticsInput)
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (μ : Measure Dimers.PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit D.weights μ)
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (window : Finset HexVertex)
    {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (hP : ∀ p ∈ firstBulkInteractionPatterns window, FirstBulkGraphContainsPattern G b u p)
    (coords : FirstBulkInteractionGraphCoordinates L T window G b u) (a : WindowEdge G → ℂ) :
    let J := firstBulkGraphSourceSet G b u
    let coefficient := firstSourceCombinedCoefficient Q D.weights (fun _ => 1)
      (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) J (firstBulkGraphFreeSourceValues G b u a) ∘
        firstSourceFiniteInputMap J
    Filter.Tendsto (fun U : Finset (ℤ × ℤ) =>
      gaussianCovarianceFunctional
        (Matrix.of (fun i j => firstIntegrationSlowKernel D
          (firstBulkSlowOutputSites U j-firstBulkSlowOutputSites U i)))
        (firstSourceInteractionWindowGaussianExponential L T D ζ.toFun D.d.1 1
          (firstBulkSlowOutputSites U) J coefficient window)) Filter.atTop
      (nhds (∫ M, windowPatternSourceObservable G
        (firstBulkCanonicalGraphCoefficients F β ξ (firstBulkInteractionPatterns window) G b u hP)
        a (planeWindowRecord G b u M) ∂μ)) := by
  dsimp only
  rw [← firstBulkInteractionOriginalGaussian_matching_of_weightedBulkLocalStatistics
    hbulk D.weights μ hμ hlim Q L T window G b u hadj hP coords a]
  exact firstBulkInteractionWindowGaussian_slow_tendsto L T D ζ hd hsep hmargin
    (firstBulkGraphSourceSet G b u) _ window

end TiltedIsing.Impl.RG
