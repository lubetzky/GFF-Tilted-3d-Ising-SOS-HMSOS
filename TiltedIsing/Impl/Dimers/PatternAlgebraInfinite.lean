-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraLocalObservable
import Mathlib.Tactic

/-!
# Infinite-volume source and pattern normalization

Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`], conditional on the weighted-bulk input.
The equality is for the actual source-and-pattern exponential. Auxiliary variables
realize an arbitrary physical covariance without imposing invertibility of its minor.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- Permutations and complete-graph perfect matchings are the same finite carrier. -/
def completeWindowMatchingEquiv (N : ℕ) :
    Equiv.Perm (Fin N) ≃ BipartitePerfectMatching (completeWindowGraph N) where
  toFun := completeWindowMatching
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem completeWindowMatchingEquiv_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    completeWindowMatchingEquiv N σ = completeWindowMatching σ := rfl

/-- The signed finite normalized identity, before any common-phase specialization. -/
theorem completeWindowGaussianPatternIdentity {N : ℕ}
    (c : BipartitePattern (completeWindowGraph N) → ℂ)
    (K A : Fin N × Fin N → ℂ)
    (hK : (bipartiteSourceKernel (completeWindowGraph N) K 0).det ≠ 0) :
    gaussianExpectation (bipartiteSourceKernel (completeWindowGraph N) K 0) hK
        (bipartiteSourceInteractionExponential c K A) =
      ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℂ) * ∏ i, K (i, σ i)) /
          (bipartiteSourceKernel (completeWindowGraph N) K 0).det *
        (bipartitePatternPolynomial c (completeWindowMatching σ) *
          Complex.exp (bipartiteMatchingSourceSum (completeWindowMatching σ) A)) := by
  rw [gaussianExpectation, bipartiteSourceInteractionExponential_mul_free]
  change bipartitePatternBerezinIntegral c K A / _ = _
  rw [bipartitePatternBerezinIdentity]
  unfold bipartitePatternMatchingSum
  rw [← (completeWindowMatchingEquiv N).sum_comp
    (fun M => bipartiteMatchingTerm K A M * bipartitePatternPolynomial c M),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [completeWindowMatchingEquiv_apply, bipartiteMatchingTerm, completeWindowMatching]
  ring

/-- The free kernel of the augmented source-and-pattern calculation. -/
noncomputable def planePatternFreeKernel {n : ℕ} (w : LiquidHoneycombWeights)
    (b₀ u₀ : Fin n ↪ HexCoord) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  bipartiteSourceKernel (completeWindowGraph (n + n))
    (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
      (planeWindowCovariance w b₀ u₀) e.1 e.2) 0

@[simp] theorem planePatternFreeKernel_eq {n : ℕ} (w : LiquidHoneycombWeights)
    (b₀ u₀ : Fin n ↪ HexCoord) :
    planePatternFreeKernel w b₀ u₀ =
      completedWindowKernel (physicalWindowKernel w b₀ u₀) (planeWindowCovariance w b₀ u₀) :=
  completeWindowGraph_sourceKernel_zero _

theorem planePatternFreeKernel_det_ne_zero {n : ℕ} (w : LiquidHoneycombWeights)
    (b₀ u₀ : Fin n ↪ HexCoord) : (planePatternFreeKernel w b₀ u₀).det ≠ 0 := by
  rw [planePatternFreeKernel_eq]
  exact completedWindowKernel_det_ne_zero _ _

/-- Physical covariance of the free Gaussian in the infinite-volume identity. -/
theorem planePatternFreeKernel_covariance {n : ℕ} (w : LiquidHoneycombWeights)
    (b₀ u₀ : Fin n ↪ HexCoord) (i j : Fin n) :
    (planePatternFreeKernel w b₀ u₀)⁻¹ (windowIndex n j) (windowIndex n i) =
      planeInverseKernel w (u₀ j) (b₀ i) := by
  rw [planePatternFreeKernel_eq, completedWindowKernel_inv_physical]
  rfl

/-- The full normalized infinite-volume pattern/source identity, conditional on the
weighted-bulk input. The observable is `F(M) exp(∑ A)` and the insertion is the genuine nilpotent
exponential `exp(J_A + V_A)` from the Berezin API. -/
theorem infinitePatternSourceIdentity_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
    (hc : WindowSupportedCoefficients G c) (a : WindowEdge G → ℂ) :
    (∫ M, windowPatternSourceObservable G c a (planeWindowRecord G b₀ u₀ M) ∂μ) =
      gaussianExpectation (planePatternFreeKernel w b₀ u₀)
        (planePatternFreeKernel_det_ne_zero w b₀ u₀)
        (bipartiteSourceInteractionExponential c
          (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
            (planeWindowCovariance w b₀ u₀) e.1 e.2)
          (augmentedWindowSource G a)) := by
  rw [planeWindowIntegral_of_weightedBulkLocalStatistics hbulk w μ hμ hlim G b₀ u₀ hadj]
  refine Eq.trans ?_ (completeWindowGaussianPatternIdentity c
    (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
      (planeWindowCovariance w b₀ u₀) e.1 e.2)
    (augmentedWindowSource G a) (planePatternFreeKernel_det_ne_zero w b₀ u₀)).symm
  apply Finset.sum_congr rfl
  intro σ _
  simp only [windowPatternSourceObservable, windowRecordPatternPolynomial_permutation G c hc,
    windowRecordSource_permutation, completedWindowMatchingWeight,
    completeWindowGraph_sourceKernel_zero]

end TiltedIsing.Impl.Dimers
