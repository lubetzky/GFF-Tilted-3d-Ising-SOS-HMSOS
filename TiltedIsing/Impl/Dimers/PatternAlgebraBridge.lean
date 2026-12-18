-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.ExternalAdapters
public import TiltedIsing.Impl.Dimers.PatternAlgebraCovariance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# The conditional infinite-volume pattern bridge

See the proof of Lemma 4.2 [`lem:pattern-algebra`]. The weighted-bulk input is used verbatim from its frozen definition
closure in `ExternalAdapters`.
No existence or invertibility assumption is imposed on a finite covariance minor.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The inverse Kasteleyn covariance on enumerated black and white window vertices,
with white row and black column indices, as in the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
noncomputable def planeWindowCovariance {n : ℕ} (w : LiquidHoneycombWeights)
    (b u : Fin n → HexCoord) : Matrix (Fin n) (Fin n) ℂ :=
  fun j i => planeInverseKernel w (u j) (b i)

/-- The cylinder asserting that every edge of the enumerated partial matching is occupied
(the proof of Lemma 4.2 [`lem:pattern-algebra`]); it includes the empty event when the insertion count is zero. -/
def planeMatchingCylinder {k : ℕ} (b u : Fin k → HexCoord) : Set PlaneHoneycombMatching :=
  {M | ∀ i, M.mate (blackVertex (b i)) = whiteVertex (u i)}

theorem measurableSet_planeMatchingCylinder {k : ℕ} (b u : Fin k → HexCoord) :
    MeasurableSet (planeMatchingCylinder b u) := by
  simp only [planeMatchingCylinder, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun M : PlaneHoneycombMatching => M.mate (blackVertex (b i))) :=
    (measurable_of_finite (fun r : Fin 3 => lozengeNeighbor (blackVertex (b i)) r)).comp
      ((measurable_pi_apply (blackVertex (b i))).comp measurable_subtype_coe)
  exact hm (measurableSet_singleton (whiteVertex (u i)))

/-- `lem:pattern-algebra#infinite-volume-bridge`, conditional exactly on the weighted-bulk input.
The event probability equals the weighted inverse-Kasteleyn minor and the normalized
Gaussian Berezin expectation of the corresponding weighted paired monomial. -/
theorem patternAlgebraInfiniteVolumeBridge_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    (k : ℕ) (b u : Fin k → HexCoord)
    (hb : Function.Injective b) (hu : Function.Injective u)
    (hadj : ∀ i, honeycomb.Adj (blackVertex (b i)) (whiteVertex (u i))) :
    (((μ (planeMatchingCylinder b u)).toReal) : ℂ) =
      (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
        (Matrix.of fun i j => planeInverseKernel w (u j) (b i)).det ∧
    (((μ (planeMatchingCylinder b u)).toReal) : ℂ) =
      windowGaussianExpectation (planeWindowCovariance w b u)
        ((∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) •
          (List.ofFn fun i => pair (windowIndex k i) (windowIndex k i)).prod) := by
  have h := hbulk w μ hμ hlim k b u hb hu hadj
  constructor
  · exact h
  · rw [windowGaussianExpectation_smul]
    have hw := windowGaussianExpectation_wick (planeWindowCovariance w b u)
      (Function.Embedding.refl (Fin k)) (Function.Embedding.refl (Fin k))
    simp only [Function.Embedding.refl_apply] at hw
    rw [hw]
    exact h

/-- A cylinder has the expected complex integral, with no extra measurability premise. -/
theorem integral_planeMatchingCylinder (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] {k : ℕ} (b u : Fin k → HexCoord) :
    (∫ M, (planeMatchingCylinder b u).indicator (fun _ => (1 : ℂ)) M ∂μ) =
      (((μ (planeMatchingCylinder b u)).toReal) : ℂ) := by
  rw [integral_indicator (measurableSet_planeMatchingCylinder b u)]
  simp [measureReal_def]

/-- The bridge in a single common window. Insertion embeddings select a partial matching
from arbitrary enumerations of the black and white vertices of that window. -/
theorem planeWindowCylinder_gaussian_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n r : ℕ} (b₀ u₀ : Fin n ↪ HexCoord) (b u : Fin r ↪ Fin n)
    (hadj : ∀ i, honeycomb.Adj (blackVertex (b₀ (b i))) (whiteVertex (u₀ (u i)))) :
    (((μ (planeMatchingCylinder (b₀ ∘ b) (u₀ ∘ u))).toReal) : ℂ) =
      windowGaussianExpectation (planeWindowCovariance w b₀ u₀)
        ((∏ i, (planeEdgeWeight w (b₀ (b i)) (u₀ (u i)) : ℂ)) •
          (List.ofFn fun i => pair (windowIndex n (b i)) (windowIndex n (u i))).prod) := by
  rw [windowGaussianExpectation_smul, windowGaussianExpectation_wick]
  exact hbulk w μ hμ hlim r (b₀ ∘ b) (u₀ ∘ u)
    (b₀.injective.comp b.injective) (u₀.injective.comp u.injective) hadj

/-- Each matching-event indicator in a finite expansion is integrable. -/
theorem integrable_planeMatchingCylinder (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] {k : ℕ} (b u : Fin k → HexCoord) :
    Integrable ((planeMatchingCylinder b u).indicator (fun _ => (1 : ℂ))) μ :=
  (integrable_const _).indicator (measurableSet_planeMatchingCylinder b u)

/-- The normalized infinite-volume identity for every finite linear combination of matching
cylinders, in one common Gaussian window (the proof of Lemma 4.2 [`lem:pattern-algebra`]). Coefficients may depend on the
sources and on the pattern coefficients; they need not be positive. -/
theorem planeWindowExpansion_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (b₀ u₀ : Fin n ↪ HexCoord) {ι : Type*} [Fintype ι]
    (r : ι → ℕ) (b u : (j : ι) → Fin (r j) ↪ Fin n) (a : ι → ℂ)
    (hadj : ∀ j i, honeycomb.Adj (blackVertex (b₀ (b j i))) (whiteVertex (u₀ (u j i)))) :
    (∫ M, ∑ j, a j *
      (planeMatchingCylinder (b₀ ∘ b j) (u₀ ∘ u j)).indicator (fun _ => (1 : ℂ)) M ∂μ) =
      windowGaussianExpectation (planeWindowCovariance w b₀ u₀)
        (∑ j, (a j * ∏ i, (planeEdgeWeight w (b₀ (b j i)) (u₀ (u j i)) : ℂ)) •
          (List.ofFn fun i => pair (windowIndex n (b j i)) (windowIndex n (u j i))).prod) := by
  let : IsProbabilityMeasure μ := hμ
  rw [windowGaussianExpectation_sum]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_planeMatchingCylinder μ _ _).const_mul (a j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_planeMatchingCylinder,
    planeWindowCylinder_gaussian_of_weightedBulkLocalStatistics hbulk w μ hμ hlim b₀ u₀
      (b j) (u j) (hadj j), windowGaussianExpectation_smul, windowGaussianExpectation_smul]
  ring

/-
Statement — Lemma 4.2 [`lem:pattern-algebra`]#infinite-volume-bridge

Lean statement, verbatim:

theorem patternAlgebraInfiniteVolumeBridge_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    (k : ℕ) (b u : Fin k → HexCoord)
    (hb : Function.Injective b) (hu : Function.Injective u)
    (hadj : ∀ i, honeycomb.Adj (blackVertex (b i)) (whiteVertex (u i))) :
    (((μ (planeMatchingCylinder b u)).toReal) : ℂ) =
      (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
        (Matrix.of fun i j => planeInverseKernel w (u j) (b i)).det ∧
    (((μ (planeMatchingCylinder b u)).toReal) : ℂ) =
      windowGaussianExpectation (planeWindowCovariance w b u)
        ((∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) •
          (List.ofFn fun i => pair (windowIndex k i) (windowIndex k i)).prod)

- Hypothesis: `hbulk : WeightedBulkLocalStatisticsInput`, unchanged.
- Infinite-volume free law: `w`, `μ`, `hμ`, `hlim`, exactly as in the input.
- Every finite-window event: `k`, `b`, `u`; `hb` and `hu` say its edges are a partial matching.
- Honeycomb edges: `hadj` gives the actual endpoints in the honeycomb carrier.
- Event probability equals its weighted inverse-Kasteleyn minor: first conjunct.
- The same value is the Gaussian weighted paired monomial: second conjunct.
- Gaussian integral: `windowGaussianExpectation` is normalized Berezin integration on a
  nonsingular auxiliary kernel; `windowGaussianExpectation_wick` proves Wick from the Berezin API. No determinant or covariance nonsingularity premise is introduced on the window.
- Weights: the product of `planeEdgeWeight` is present on both sides, as prescribed by the
  weighted local-statistics formula; each Grassmann edge carries its own weight.
- Quantifier order: input, law data and law premises, then every finite insertion event.
- Constants: none.
-/

end TiltedIsing.Impl.Dimers
