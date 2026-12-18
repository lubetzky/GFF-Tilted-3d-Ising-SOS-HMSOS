-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMatchingGauge
public import TiltedIsing.Impl.RG.BulkFirstStepInteractionAction
import Mathlib.Tactic

/-! # Finite pushforward of the original admissible coefficients

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. Distinct presentations of a physical
pattern must be summed, rather than selecting one presentation. The
pushforward below retains the entire original coefficient family.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory
open scoped FirstSourceGaussianBanach

/-- Push forward a finite coefficient family along its physical pattern
encoding (the proof of Theorem 5.13 [`thm:bulk-first-step`]). All preimages contribute. -/
noncomputable def firstBulkPushforwardCoefficient {I : Type*} [Fintype I]
    {n : ℕ} {G : FiniteBipartiteGraph n}
    (encode : I → BipartitePattern G) (coefficient : I → ℂ)
    (P : BipartitePattern G) : ℂ :=
  ∑ i, if encode i = P then coefficient i else 0

/-- Pushforward retains the exact interaction polynomial, without an
injectivity assumption on pattern presentations. -/
theorem firstBulkPushforwardCoefficient_potential {I : Type*} [Fintype I]
    {n : ℕ} {G : FiniteBipartiteGraph n}
    (encode : I → BipartitePattern G) (coefficient : I → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartitePatternPotential (firstBulkPushforwardCoefficient encode coefficient) K A =
      ∑ i, coefficient i • bipartitePatternGrassmannMonomial K A (encode i) := by
  simp only [bipartitePatternPotential,Finset.sum_map_toList,
    firstBulkPushforwardCoefficient,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ite_smul,zero_smul]
  simp

/-- A physical encoding makes the pushed-forward family vanish on every
auxiliary pattern. This proves the support obligation of the exact matching
API, rather than assuming it of a newly chosen coefficient family. -/
theorem firstBulkPushforwardCoefficient_supported {I : Type*} [Fintype I]
    {n : ℕ} (G : FiniteBipartiteGraph n)
    (encode : I → BipartitePattern (completeWindowGraph (n+n)))
    (coefficient : I → ℂ)
    (hphysical : ∀ i, IsPhysicalWindowPattern G (encode i)) :
    WindowSupportedCoefficients G (firstBulkPushforwardCoefficient encode coefficient) := by
  intro P hP
  change (∑ i, if encode i = P then coefficient i else 0) = 0
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (fun (h : encode i = P) => hP (h ▸ hphysical i))

set_option backward.isDefEq.respectTransparency false in
/-- Exact matching recovery for an independently indexed finite family.
The only law input is the weighted-bulk input, verbatim. Pattern encoding and
coefficients remain visible in the original insertion on the left. -/
theorem firstBulkIndexedPatternGaussian_matching_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure Dimers.PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    {I : Type*} [Fintype I]
    (encode : I → BipartitePattern (completeWindowGraph (n+n)))
    (coefficient : I → ℂ)
    (hphysical : ∀ i, IsPhysicalWindowPattern G (encode i)) (a : WindowEdge G → ℂ) :
    let K := fun e => completedWindowKernel (physicalWindowKernel w b u)
      (planeWindowCovariance w b u) e.1 e.2
    gaussianCovarianceFunctional (planePatternFreeKernel w b u)⁻¹
      (NormedSpace.exp (ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
        (bipartiteFreeSource (completeWindowGraph (n+n)) K (augmentedWindowSource G a) +
          ∑ i, coefficient i • bipartitePatternGrassmannMonomial K
            (augmentedWindowSource G a) (encode i)))) =
      ∫ M, windowPatternSourceObservable G (firstBulkPushforwardCoefficient encode coefficient)
        a (planeWindowRecord G b u M) ∂μ := by
  dsimp only
  rw [← firstBulkPushforwardCoefficient_potential]
  exact firstBulkDualSourceExponential_matching_of_weightedBulkLocalStatistics
    hbulk w μ hμ hlim G b u hadj _
      (firstBulkPushforwardCoefficient_supported G encode coefficient hphysical) a

end TiltedIsing.Impl.RG
