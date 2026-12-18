-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepGraphSourceEncoding
import Mathlib.Tactic

/-! # Exact matching recovery for the original admissible coefficients

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The Gaussian insertion below is the independently
defined original admissible action, with the physical source lifted to
both the interaction and the free-source carrier. The graph coefficients
are constructed from the original family and not supplied as hypotheses.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The entire original source-and-interaction action equals the exact
matching adapter insertion, before either exponential or integration. -/
theorem firstBulkOriginalPhysicalAction_graph
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (P : Finset RGPlanarPattern) {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (hP : ∀ p ∈ P, FirstBulkGraphContainsPattern G b u p)
    (w : LiquidHoneycombWeights) (a : WindowEdge G → ℂ) :
    firstBulkOriginalPhysicalAction F β ξ w (fun _ => 1)
      (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) P
      (firstBulkGraphSourceSet G b u) (firstBulkGraphFreeSourceValues G b u a)
      (firstBulkGraphField b u) =
    ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
      (bipartiteFreeSource (completeWindowGraph (n+n))
          (fun e => completedWindowKernel (physicalWindowKernel w b u)
            (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a) +
        bipartitePatternPotential (firstBulkCanonicalGraphCoefficients F β ξ P G b u hP)
          (fun e => completedWindowKernel (physicalWindowKernel w b u)
            (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a)) := by
  rw [map_add]
  unfold firstBulkOriginalPhysicalAction
  rw [firstBulkGraphFreeSource_original G b u hadj w a]
  apply Eq.trans (add_comm _ _)
  congr 1
  unfold firstBulkCanonicalGraphCoefficients
  rw [firstBulkPushforwardCoefficient_potential,map_sum]
  rw [← Finset.sum_coe_sort P]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_smul]
  exact firstBulkOriginalGraph_monomial G b u p.val (hP p.val p.property) w a _

set_option backward.isDefEq.respectTransparency false in
/-- Exact physical matching recovery with the original admissible
coefficients, conditional only on the weighted-bulk input. The original action
is compared before exponentiating, so no branch or cancellation is hidden. -/
theorem firstBulkCanonicalPhysicalGaussian_matching_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure Dimers.PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (P : Finset RGPlanarPattern) {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (hP : ∀ p ∈ P, FirstBulkGraphContainsPattern G b u p) (a : WindowEdge G → ℂ) :
    gaussianCovarianceFunctional (planePatternFreeKernel w b u)⁻¹
      (NormedSpace.exp (firstBulkOriginalPhysicalAction F β ξ w (fun _ => 1)
        (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) P
        (firstBulkGraphSourceSet G b u) (firstBulkGraphFreeSourceValues G b u a)
        (firstBulkGraphField b u))) =
      ∫ M, windowPatternSourceObservable G (firstBulkCanonicalGraphCoefficients F β ξ P G b u hP)
        a (planeWindowRecord G b u M) ∂μ := by
  rw [firstBulkOriginalPhysicalAction_graph F β ξ P G b u hadj hP w a]
  exact firstBulkDualSourceExponential_matching_of_weightedBulkLocalStatistics
    hbulk w μ hμ hlim G b u hadj _
      (firstBulkCanonicalGraphCoefficients_supported F β ξ P G b u hP) a

set_option backward.isDefEq.respectTransparency false in
/-- The original admissible finite-window generating function retains its
vertex gauge factor, for both colors and every complex shift. No gauge
covariance is asserted for individual cutoff effective kernels. -/
theorem firstBulkCanonicalPhysicalGaussian_gauge_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure Dimers.PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (P : Finset RGPlanarPattern) {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (hP : ∀ p ∈ P, FirstBulkGraphContainsPattern G b u p)
    (v : Fin n ⊕ Fin n) (hv : FirstBulkWindowFullStar G b u v)
    (a : WindowEdge G → ℂ) (t : ℂ) :
    let Z := fun a => gaussianCovarianceFunctional (planePatternFreeKernel w b u)⁻¹
      (NormedSpace.exp (firstBulkOriginalPhysicalAction F β ξ w (fun _ => 1)
        (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) P
        (firstBulkGraphSourceSet G b u) (firstBulkGraphFreeSourceValues G b u a)
        (firstBulkGraphField b u)))
    Z (firstBulkWindowGaugeShift G a v t) = Complex.exp t * Z a := by
  dsimp only
  rw [firstBulkCanonicalPhysicalGaussian_matching_of_weightedBulkLocalStatistics
      hbulk w μ hμ hlim F β ξ P G b u hadj hP,
    firstBulkCanonicalPhysicalGaussian_matching_of_weightedBulkLocalStatistics
      hbulk w μ hμ hlim F β ξ P G b u hadj hP]
  exact firstBulkWindowMatchingIntegral_gauge G b u v hv _ a t μ

end TiltedIsing.Impl.RG
