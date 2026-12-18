-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsBulkWindow
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode

/-! # Bulk SOS history-window fermion identity
§4.2 [`sec:sos-canonical`]. The left side sums complete finite
planar decorations rather than defining a partition as a polynomial.
Only the infinite free expectation uses the weighted-bulk input. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann
open MeasureTheory Filter Topology TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- The source observable of the actual Ω-windowed decorated planar gas. -/
def sosBulkWindowSourceObservable {m : ℕ} (G : FiniteBipartiteGraph m)
    (b u : Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (a : WindowEdge G → ℂ) (R : Finset (WindowEdge G)) : ℂ :=
  ((sosBulkWindowHistoryPartition G b u β Ω R).toReal : ℂ) *
    Complex.exp (windowRecordSource G a R)

/-- The bulk direct-fermion identity with the literal enlarged SOS history
partition. The free law is arbitrary with the source local-limit properties.
Conditional on mixed envelopes and exactly the frozen weighted-bulk input. -/
theorem sosCanonicalFermions_bulkWindowIdentity_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement) (hbulk : WeightedBulkLocalStatisticsInput) :
    ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (w : LiquidHoneycombWeights) (μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
      (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
      (m : ℕ) (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
      (hadj : ∀ e ∈ G.edges,
        honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
      (Ω : Finset (HexVertex × HexVertex)) (a : WindowEdge G → ℂ),
      (∀ R : Finset (WindowEdge G), sosBulkWindowHistoryPartition G b u β Ω R ≠ ⊤) ∧
      (∫ M, sosBulkWindowSourceObservable G b u β Ω a (planeWindowRecord G b u M) ∂μ) =
        gaussianExpectation (planePatternFreeKernel w b u) (planePatternFreeKernel_det_ne_zero w b u)
          (bipartiteSourceInteractionExponential (sosBulkWindowCoefficient G b u β Ω)
            (fun e => completedWindowKernel (physicalWindowKernel w b u)
              (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a)) := by
  filter_upwards [sosBulkWindowHistoryPartition_toReal] with β hb
  intro n Θ₁ Θ₂ B w μ hμ hlim m G b u hadj Ω a
  refine ⟨fun R => (hb n Θ₁ Θ₂ B m G b u Ω R).1, ?_⟩
  have hobs : sosBulkWindowSourceObservable G b u β Ω a =
      windowPatternSourceObservable G (sosBulkWindowCoefficient G b u β Ω) a := by
    funext R
    unfold sosBulkWindowSourceObservable windowPatternSourceObservable
    rw [(hb n Θ₁ Θ₂ B m G b u Ω R).2]
  rw [hobs]
  exact directFermionIdentity_infinite_of_weightedBulkLocalStatistics hbulk w μ hμ hlim
    G b u hadj _ (sosBulkWindowCoefficient_supported G b u β Ω) a

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosBulkWindowSourceObservable`

```lean
def sosBulkWindowSourceObservable {m: ℕ} (G: FiniteBipartiteGraph m)
 (b u: Fin m ↪ HexCoord) (β : ℝ) (Ω : Finset (HexVertex × HexVertex))
 (a: WindowEdge G → ℂ) (R: Finset (WindowEdge G)): ℂ
```

### `sosCanonicalFermions_bulkWindowIdentity_of_mixedEnvelopes`

```lean
theorem sosCanonicalFermions_bulkWindowIdentity_of_mixedEnvelopes
 (_hMixed: SosMixedEnvelopesStatement) (hbulk: WeightedBulkLocalStatisticsInput):
 ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (w: LiquidHoneycombWeights) (μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
 (hμ : IsProbabilityMeasure μ) (hlim: IsFreeTorusLocalLimit w μ)
 (m: ℕ) (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (hadj: ∀ e ∈ G.edges,
 honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
 (Ω : Finset (HexVertex × HexVertex)) (a: WindowEdge G → ℂ),
 (∀ R: Finset (WindowEdge G), sosBulkWindowHistoryPartition G b u β Ω R ≠ ⊤) ∧
 (∫ M, sosBulkWindowSourceObservable G b u β Ω a (planeWindowRecord G b u M) ∂μ) =
 gaussianExpectation (planePatternFreeKernel w b u) (planePatternFreeKernel_det_ne_zero w b u)
 (bipartiteSourceInteractionExponential (sosBulkWindowCoefficient G b u β Ω)
 (fun e => completedWindowKernel (physicalWindowKernel w b u)
 (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a))
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/

/-!

## Source clause map — `thm:history-rg-input#bulk-window-identity`

* §4.2 [`sec:sos-canonical`]: the left integrand is `sosBulkWindowSourceObservable`, whose partition is the literal sum over `SosBulkWindowHistory`, retaining the complete independent physical two-step decorations of every compatible connected enlarged pattern.
* Actual histories, rather than a polynomial definition: `sosBulkWindowDecorationWeight` is the physical Boltzmann weight; `sosBulkWindowHistoryPartition_eq_sum` and `..._toReal` prove its exact collection expansion and finiteness before taking `toReal`. `sosBulkWindowActivity_eq_parts` identifies every supported coefficient with the literal planar enlarged history coefficient.
* The Ω restriction is imposed on the enlarged interaction pattern. All physical source edges remain universal in a; they are not truncated a second time by Ω.
* Input: `hbulk : WeightedBulkLocalStatisticsInput` is exactly the frozen weighted-bulk input (`External/WeightedBulkLocalStatistics.lean`). This is the only external condition. The honeycomb-parity input is not used. The free-liquid law-existence input is unnecessary here because the statement is universal in a supplied free probability law μ with the source local-limit property; existence of such a law is not asserted by this identity.
* Internal conditional scope: `_hMixed : SosMixedEnvelopesStatement`, exactly the requested condition.
* Liquid weights, free law, source window and embeddings are the universal w, μ, hμ, hlim, m, G, b, u, hadj, Ω and a. The large-β regime precedes all of them; B is the standing source scale object.
* Conclusion: the first conjunct proves every actual history partition is finite. The second is precisely the direct fermion identity with the SOS history partition on the left and its actual enlarged SOS interaction on the right, using the physical free covariance normalization.
-/
