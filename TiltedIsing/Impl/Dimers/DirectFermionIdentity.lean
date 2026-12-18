-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.HmsosFermionsPlanarHexagonalFaceApplication
public import TiltedIsing.Impl.Dimers.PatternAlgebraInfinite

/-!
# Exact source weighted fermion identity

The displayed identity eq. (4.6) [`eq:direct-fermion-identity`].
The finite planar and infinite volume alternatives use the already constructed finite-region
application and the conditional infinite pattern bridge, respectively.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The finite planar instance of the source weighted identity. Here the fiber partition on a
matching is the common-pattern polynomial `F(M)` and `bipartiteFreeExpectation` is the finite
free dimer expectation (Corollary 4.9 [`prop:hmsos-fermions`]). The fixed exterior matching supplies the phase by
`hmsosFermions_planarHexagonalFaceApplication`. -/
theorem directFermionIdentity_planar
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (c : BipartitePattern E.graph → ℂ)
    (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
    (hpos : ∀ e ∈ E.graph.edges, 0 < K e)
    (M₀ : BipartitePerfectMatching E.graph) :
    ∃ hK : (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det ≠ 0,
      bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
        bipartitePatternPolynomial c M *
          Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0)
        hK (bipartiteSourceInteractionExponential c
          (fun e => (K e : ℂ)) A) := by
  exact hmsosFermions_planarHexagonalFaceApplication E T hclosed c K A hpos M₀

/-- The infinite volume instance of the source weighted identity, conditional only on the
weighted bulk local statistics input used by the infinite-volume pattern-algebra
bridge (eq. (4.6) [`eq:direct-fermion-identity`]). -/
theorem directFermionIdentity_infinite_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges,
      honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
    (hc : WindowSupportedCoefficients G c) (a : WindowEdge G → ℂ) :
    (∫ M, windowPatternSourceObservable G c a
      (planeWindowRecord G b₀ u₀ M) ∂μ) =
      gaussianExpectation (planePatternFreeKernel w b₀ u₀)
        (planePatternFreeKernel_det_ne_zero w b₀ u₀)
        (bipartiteSourceInteractionExponential c
          (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
            (planeWindowCovariance w b₀ u₀) e.1 e.2)
          (augmentedWindowSource G a)) := by
  exact infinitePatternSourceIdentity_of_weightedBulkLocalStatistics hbulk w μ hμ hlim
    G b₀ u₀ hadj c hc a

/-- `eq:direct-fermion-identity`, stated for its planar finite-volume and infinite-volume
branches. The first branch has the fixed-boundary-lift hypotheses from Corollary 4.9 [`prop:hmsos-fermions`]. The second
branch uses the infinite free law and its local-limit hypotheses; its external input is inherited from
the infinite-volume `lem:pattern-algebra` dependency. -/
theorem eqDirectFermionIdentity
    (hbulk : WeightedBulkLocalStatisticsInput) :
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
      (hclosed : ∀ v ∈ R, T.mate v ∈ R)
      (c : BipartitePattern E.graph → ℂ)
      (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
      (hpos : ∀ e ∈ E.graph.edges, 0 < K e)
      (M₀ : BipartitePerfectMatching E.graph),
      ∃ hK : (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det ≠ 0,
        bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
          bipartitePatternPolynomial c M *
            Complex.exp (bipartiteMatchingSourceSum M A)) =
        gaussianExpectation (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0)
          hK (bipartiteSourceInteractionExponential c
            (fun e => (K e : ℂ)) A)) ∧
    (∀ (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
      (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
      {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
      (hadj : ∀ e ∈ G.edges,
        honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
      (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
      (hc : WindowSupportedCoefficients G c) (a : WindowEdge G → ℂ),
      (∫ M, windowPatternSourceObservable G c a
        (planeWindowRecord G b₀ u₀ M) ∂μ) =
        gaussianExpectation (planePatternFreeKernel w b₀ u₀)
          (planePatternFreeKernel_det_ne_zero w b₀ u₀)
          (bipartiteSourceInteractionExponential c
            (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
              (planeWindowCovariance w b₀ u₀) e.1 e.2)
            (augmentedWindowSource G a))) := by
  constructor
  · intro R n E T hclosed c K A hpos M₀
    exact directFermionIdentity_planar E T hclosed c K A hpos M₀
  · intro w μ hμ hlim n G b₀ u₀ hadj c hc a
    exact directFermionIdentity_infinite_of_weightedBulkLocalStatistics hbulk
      w μ hμ hlim G b₀ u₀ hadj c hc a

/-!
## Statement — `eq:direct-fermion-identity`

Lean statement, verbatim:

```lean
theorem eqDirectFermionIdentity
    (hbulk : WeightedBulkLocalStatisticsInput) :
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
      (hclosed : ∀ v ∈ R, T.mate v ∈ R)
      (c : BipartitePattern E.graph → ℂ)
      (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
      (hpos : ∀ e ∈ E.graph.edges, 0 < K e)
      (M₀ : BipartitePerfectMatching E.graph),
      ∃ hK : (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det ≠ 0,
        bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
          bipartitePatternPolynomial c M *
            Complex.exp (bipartiteMatchingSourceSum M A)) =
        gaussianExpectation (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0)
          hK (bipartiteSourceInteractionExponential c
            (fun e => (K e : ℂ)) A)) ∧
    (∀ (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
      (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
      {n : ℕ} (G : FiniteBipartiteGraph n) (b₀ u₀ : Fin n ↪ HexCoord)
      (hadj : ∀ e ∈ G.edges,
        honeycomb.Adj (blackVertex (b₀ e.1)) (whiteVertex (u₀ e.2)))
      (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
      (hc : WindowSupportedCoefficients G c) (a : WindowEdge G → ℂ),
      (∫ M, windowPatternSourceObservable G c a
        (planeWindowRecord G b₀ u₀ M) ∂μ) =
        gaussianExpectation (planePatternFreeKernel w b₀ u₀)
          (planePatternFreeKernel_det_ne_zero w b₀ u₀)
          (bipartiteSourceInteractionExponential c
            (fun e => completedWindowKernel (physicalWindowKernel w b₀ u₀)
              (planeWindowCovariance w b₀ u₀) e.1 e.2)
            (augmentedWindowSource G a)))
```

* Source law alternatives: first conjunct is the finite planar free law with fixed exterior
  matching; second is the infinite-volume liquid law.
* Finite planar region and boundary lift (Corollary 4.9 [`prop:hmsos-fermions`]): `R`, `E`, `T`, `hclosed`; the region's
  enumerated induced honeycomb graph is `E.graph`.
* Finite-volume free weights and normalization (Corollary 4.9 [`prop:hmsos-fermions`]): `K`, `hpos`, `M₀`; the latter
  witnesses a nonempty matching set for the normalized free law.
* Infinite-volume free law and inverse Kasteleyn data (Corollary 4.9 [`prop:hmsos-fermions`]): `w`, `μ`, `hμ`, `hlim`;
  `planePatternFreeKernel` is the normalized auxiliary realization of the physical covariance.
* Fixed finite window and sources (Corollary 4.9 [`prop:hmsos-fermions`]): `G`, `b₀`, `u₀`, `hadj`, and `a`; `hc` makes
  coefficients vanish outside the physical window.
* Pattern coefficients and source (`c`, `A`) (Corollary 4.9 [`prop:hmsos-fermions`]): finite-window coefficients and
  source are passed to the common pattern algebra.
* Displayed conclusion (eq. (4.6) [`eq:direct-fermion-identity`]): the two branch equalities are the finite and infinite
  presentations of the source weighted expectation / normalized Grassmann expectation.
* `hbulk` is exactly the input required by the existing infinite-volume
  `lem:pattern-algebra` bridge; the finite planar branch does not use it.
* The coefficient-envelope, label and gauge clauses of the enclosing proposition are not part
  of this displayed equation node and are addressed by `prop:hmsos-fermions`.

-/

end TiltedIsing.Impl.Dimers

end
