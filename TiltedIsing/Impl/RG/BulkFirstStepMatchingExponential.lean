-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
public import TiltedIsing.Impl.Dimers.PatternAlgebraInfinite
import Mathlib.Tactic

/-! # Analytic Gaussian exponentials and the exact matching observable

See the proof of Lemma 4.2 [`lem:pattern-algebra`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The analytic exponential in the first
integration equals the nilpotent polynomial exponential in the pattern-algebra identity. Positive dual transposition then identifies
the white-row/black-column convention on the whole original insertion.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The analytic and algebraic exponentials agree for every nilpotent
element of the original finite Grassmann algebra. -/
theorem firstBulkNormedExp_eq_nilpotentExp {d : ℕ}
    (x : Algebra d) (hx : IsNilpotent x) :
    NormedSpace.exp x = IsNilpotent.exp x := by
  obtain ⟨k,hk⟩ := hx
  rw [NormedSpace.exp_eq_tsum ℚ,IsNilpotent.exp_eq_sum hk]
  apply tsum_eq_sum
  intro n hn
  have hkn : k ≤ n := by simpa only [Finset.mem_range,not_lt] using hn
  rw [pow_eq_zero_of_le hkn hk,smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- For the source's actual finite graph potential, nilpotence is
proved by the pattern algebra rather than required as a premise. -/
theorem firstBulkSourceExp_eq_patternExponential {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    NormedSpace.exp (bipartiteFreeSource G K A + bipartitePatternPotential c K A) =
      bipartiteSourceInteractionExponential c K A :=
  firstBulkNormedExp_eq_nilpotentExp _ (bipartiteSourceInteraction_isNilpotent c K A)

set_option backward.isDefEq.respectTransparency false in
/-- Exact matching recovery in the dual convention used by the
canonical selected-patch calculation. This is the full source/pattern
exponential, not a one-edge or a determinant-only surrogate. The
weighted-bulk input is used verbatim, and physical covariance minors may be singular.
The auxiliary free kernel is the independently constructed one. -/
theorem firstBulkDualSourceExponential_matching_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure Dimers.PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
    (c : BipartitePattern (completeWindowGraph (n+n)) → ℂ)
    (hc : WindowSupportedCoefficients G c) (a : WindowEdge G → ℂ) :
    gaussianCovarianceFunctional (planePatternFreeKernel w b₀ u₀)⁻¹
      (NormedSpace.exp (ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
        (bipartiteFreeSource (completeWindowGraph (n+n))
            (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
              (planeWindowCovariance w b₀ u₀) e.1 e.2) (augmentedWindowSource G a) +
          bipartitePatternPotential c
            (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
              (planeWindowCovariance w b₀ u₀) e.1 e.2) (augmentedWindowSource G a)))) =
    ∫ M, windowPatternSourceObservable G c a (planeWindowRecord G b₀ u₀ M) ∂μ := by
  rw [firstBulkGaussian_dual_exponential,firstBulkSourceExp_eq_patternExponential]
  rw [gaussianCovarianceFunctional_eq_gaussianExpectation _ (planePatternFreeKernel_det_ne_zero w b₀ u₀)]
  rw [gaussianExpectationLinearMap_apply]
  exact (infinitePatternSourceIdentity_of_weightedBulkLocalStatistics
    hbulk w μ hμ hlim G b₀ u₀ hadj c hc a).symm

end TiltedIsing.Impl.RG
