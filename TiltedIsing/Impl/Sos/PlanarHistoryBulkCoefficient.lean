-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryContributingReference

/-! # Reference-free literal finite-planar SOS coefficients

See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; §4.2 [`sec:sos-canonical`]. The bulk
object is the literal sum over finite actual histories. Its containing
reference is chosen only to implement that sum, and is eliminated by
the proved weight-preserving contributing-history equivalence.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A finite connected planar-extendable lozenge pattern. Extendability
is a property, rather than a reference label in the object carrier. -/
structure SosPlanarHistoryPattern where
  tiles : Finset (HexVertex × HexVertex)
  extendable : ∃ φ : PlanarFootprintReference, (tiles : Set _) ⊆ φ.tiling
  connected : (honeycomb.induce (triangleSupport tiles : Set HexVertex)).Connected

/-- The reference-free bulk enlarged SOS coefficient and its two source
parts, each literally the finite decorated-history sum. The chosen
reference is auxiliary and is absent from every summation index. -/
def sosPlanarEnlargedParts (β : ℝ) (P : SosPlanarHistoryPattern) : ENNReal × ENNReal × ENNReal :=
  let φ := Classical.choose P.extendable
  (sosPlanarEnlargedCoefficientAt φ β P.tiles,
    sosPlanarEnlargedThinCoefficientAt φ β P.tiles,
    sosPlanarEnlargedFatCoefficientAt φ β P.tiles)

/-- Every compatible containing reference computes exactly the same
literal bulk coefficient triple in the source radius regime. -/
theorem sosPlanarEnlargedParts_eq_literal (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : SosPlanarHistoryPattern) (φ : PlanarFootprintReference)
    (hφ : (P.tiles : Set _) ⊆ φ.tiling) :
    sosPlanarEnlargedParts β P =
      (sosPlanarEnlargedCoefficientAt φ β P.tiles,
        sosPlanarEnlargedThinCoefficientAt φ β P.tiles,
        sosPlanarEnlargedFatCoefficientAt φ β P.tiles) := by
  obtain ⟨hf, ht, hfat⟩ := sosPlanarEnlargedParts_reference_independent_of_radius
    (Classical.choose P.extendable) φ β hR P.tiles
    (Classical.choose_spec P.extendable) hφ P.connected
  exact Prod.ext hf (Prod.ext ht hfat)

/-- The bulk definition's reference choice is eliminated by an actual
bijection of the complete source-contributing decorated histories. -/
def sosPlanarEnlargedParts_historyEquiv (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : SosPlanarHistoryPattern) (φ : PlanarFootprintReference)
    (hφ : (P.tiles : Set _) ⊆ φ.tiling) :
    SosPlanarContributingHistory (Classical.choose P.extendable) β P.tiles ≃
      SosPlanarContributingHistory φ β P.tiles :=
  planarHistory_contributingReferenceEquiv_of_radius (Classical.choose P.extendable) φ β hR P.tiles
    (Classical.choose_spec P.extendable) hφ P.connected

/-- The bulk history equivalence preserves the two actual physical stage
energies and the separate thin/fat classification. -/
theorem sosPlanarEnlargedParts_historyEquiv_data (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : SosPlanarHistoryPattern) (φ : PlanarFootprintReference)
    (hφ : (P.tiles : Set _) ⊆ φ.tiling)
    (h : SosPlanarContributingHistory (Classical.choose P.extendable) β P.tiles) :
    (sosPlanarEnlargedParts_historyEquiv β hR P φ hφ h).1.excess1 = h.1.excess1 ∧
    (sosPlanarEnlargedParts_historyEquiv β hR P φ hφ h).1.excess2 = h.1.excess2 ∧
    ((sosPlanarEnlargedParts_historyEquiv β hR P φ hφ h).1.summandThin β P.tiles ↔
      h.1.summandThin β P.tiles) :=
  planarHistory_contributingReferenceEquiv_data_of_radius (Classical.choose P.extendable) φ β hR P.tiles
    (Classical.choose_spec P.extendable) hφ P.connected h

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual finite-history transport

The statements below are verbatim in their enclosing namespace and
section-variable context. They are proved construction declarations;
source thresholds and source-node quantifiers are not replaced by helper
embedding hypotheses.

* `φ`, `ψ` are actual ended monotone planar references. `Q`, `P.tiles`
 denote the finite lozenge pattern. `hQφ`, `hQψ`, `hφ` place it in the
 containing tilings; `hconn` or `P.connected` is exactly connectedness
 of the induced honeycomb graph on its complete triangle support.
* `h`, `a`, `g`, `d`, `C` are actual complete histories, actual unordered
 stage members and actual carried-overlap components. Window and
 realization witnesses are absent from their counting carrier.
* `hR` is the source scale regime `2 ≤ historyRadius β`. Declarations
 named `of_radius` explicitly expose that construction regime. `hL`
 is the source long-row regime when comparing retained periodic rows.
* Finite windows and transverse embedding records are helper construction
 data; they are to be obtained smallness for the source node.
* `K` is the one integral diagonal displacement of a connected lifted
 pattern. `v` is a general physical translation; owner and transverse-slot
 displacements retain each actual sorting axis and face normal.
* `L`, `U`, `hbox` express the coordinate bounding box of actual
 prescribed physical reference faces. `hP` bounds complete assigned
 footprints. Intermediate normal dots and retained state orders supply
 the quantitative sandwiches; their conclusions bound actual changes.
* Every component-energy conclusion uses the physical isolated bond
 sums and the actual intermediate inner reference. Every slice/tube
 conclusion retains the full interval, center carrier and positive-area
 closure. Exact unions remove repeated incidences only at the set level.
* `summandIncluded` is exactly the nonempty connected enlarged graph
 with prescribed exact union. `summandThin` is exactly the source
 high-excess mass threshold, and fat is its complement.
* `SosPlanarHistoryPattern.extendable` is a property, not another
 reference counting label. `sosPlanarEnlargedParts` evaluates the
 literal full/thin/fat history sums in one auxiliary containing reference;
 `eq_literal` and `historyEquiv_data` eliminate that reference choice.

### `sosPlanarEnlargedParts`

```lean
def sosPlanarEnlargedParts (β : ℝ) (P: SosPlanarHistoryPattern): ENNReal × ENNReal × ENNReal
```

### `sosPlanarEnlargedParts_eq_literal`

```lean
theorem sosPlanarEnlargedParts_eq_literal (β : ℝ) (hR: 2 ≤ historyRadius β)
 (P: SosPlanarHistoryPattern) (φ : PlanarFootprintReference)
 (hφ : (P.tiles: Set _) ⊆ φ.tiling):
 sosPlanarEnlargedParts β P =
 (sosPlanarEnlargedCoefficientAt φ β P.tiles,
 sosPlanarEnlargedThinCoefficientAt φ β P.tiles,
 sosPlanarEnlargedFatCoefficientAt φ β P.tiles)
```

### `sosPlanarEnlargedParts_historyEquiv`

```lean
def sosPlanarEnlargedParts_historyEquiv (β : ℝ) (hR: 2 ≤ historyRadius β)
 (P: SosPlanarHistoryPattern) (φ : PlanarFootprintReference)
 (hφ : (P.tiles: Set _) ⊆ φ.tiling):
 SosPlanarContributingHistory (Classical.choose P.extendable) β P.tiles ≃
 SosPlanarContributingHistory φ β P.tiles
```

### `sosPlanarEnlargedParts_historyEquiv_data`

```lean
theorem sosPlanarEnlargedParts_historyEquiv_data (β : ℝ) (hR: 2 ≤ historyRadius β)
 (P: SosPlanarHistoryPattern) (φ : PlanarFootprintReference)
 (hφ : (P.tiles: Set _) ⊆ φ.tiling)
 (h: SosPlanarContributingHistory (Classical.choose P.extendable) β P.tiles):
 (sosPlanarEnlargedParts_historyEquiv β hR P φ hφ h).1.excess1 = h.1.excess1 ∧
 (sosPlanarEnlargedParts_historyEquiv β hR P φ hφ h).1.excess2 = h.1.excess2 ∧
 ((sosPlanarEnlargedParts_historyEquiv β hR P φ hφ h).1.summandThin β P.tiles ↔
 h.1.summandThin β P.tiles)
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosPlanarHistoryPattern`

```lean
structure SosPlanarHistoryPattern
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
