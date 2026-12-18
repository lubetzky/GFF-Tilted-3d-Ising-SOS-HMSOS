-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryShiftEnlargement

/-! # Literal planar summand tests under diagonal lift changes

See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The complete
intrinsic history carrier, source graph test and thin/fat label commute
with the common diagonal translation of a connected pattern lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {φ : PlanarFootprintReference}

/-- The actual selected-pattern overlap graph is unchanged under a
diagonal lift change, with its complete component bijection retained. -/
def planarHistory_shift_enlargedGraphIso (K : ℤ) (h : SosFinitePlanarHistory φ) (β : ℝ) :
    h.enlargedGraph β ≃g (h.shift (K, K, K)).enlargedGraph β where
  toEquiv := (planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv
  map_rel_iff' := by
    intro C D
    change ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C ≠
      (planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv D ∧
      ((h.shift (K, K, K)).selectedPattern β
        ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) ∩
       (h.shift (K, K, K)).selectedPattern β
        ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv D)).Nonempty) ↔
      (C ≠ D ∧ (h.selectedPattern β C ∩ h.selectedPattern β D).Nonempty)
    rw [((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv).injective.ne_iff,
      planarHistory_shift_selectedPattern, planarHistory_shift_selectedPattern]

/-- The complete literal finite-history summand test is independent of
the common diagonal lift choice. -/
theorem planarHistory_shift_summandIncluded (K : ℤ) (h : SosFinitePlanarHistory φ)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    (h.shift (K, K, K)).summandIncluded β Q ↔ h.summandIncluded β Q := by
  let e := (planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv
  unfold SosFinitePlanarHistory.summandIncluded
  rw [← (planarHistory_shift_enlargedGraphIso K h β).connected_iff,
    ← e.surjective.iUnion_comp]
  simp only [e, planarHistory_shift_selectedPattern]
  exact and_congr_left (fun _ => e.nonempty_congr.symm)

/-- The literal planar thin classification, and hence its fat complement,
is independent of the common diagonal lift choice. -/
theorem planarHistory_shift_summandThin (K : ℤ) (h : SosFinitePlanarHistory φ)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    (h.shift (K, K, K)).summandThin β Q ↔ h.summandThin β Q := by
  unfold SosFinitePlanarHistory.summandThin
  rw [planarHistory_shift_highExcessMass]

/-- Diagonal translation restricts to a bijection of the complete contributing
intrinsic history spaces, with no window or realization counting index. -/
def planarHistory_shift_contributingEquiv (K : ℤ) (φ : PlanarFootprintReference)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    {h : SosFinitePlanarHistory φ // h.summandIncluded β Q} ≃
      {h : SosFinitePlanarHistory (planarHistory_referenceShift (K, K, K) φ) // h.summandIncluded β Q} :=
  (planarHistory_translationEquiv (K, K, K) φ).subtypeEquiv
    (fun h => (planarHistory_shift_summandIncluded K h β Q).symm)

/-- The diagonal contributing-history equivalence preserves both actual
physical stage energies and the actual thin/fat classification. -/
theorem planarHistory_shift_contributingEquiv_data (K : ℤ) (φ : PlanarFootprintReference)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex))
    (h : {h : SosFinitePlanarHistory φ // h.summandIncluded β Q}) :
    (planarHistory_shift_contributingEquiv K φ β Q h).1.excess1 = h.1.excess1 ∧
    (planarHistory_shift_contributingEquiv K φ β Q h).1.excess2 = h.1.excess2 ∧
    ((planarHistory_shift_contributingEquiv K φ β Q h).1.summandThin β Q ↔ h.1.summandThin β Q) :=
  ⟨(h.1.shift_excess (K, K, K)).1, (h.1.shift_excess (K, K, K)).2.1,
    planarHistory_shift_summandThin K h.1 β Q⟩

/-- All three literal history sums are unchanged by the common diagonal
lift choice, by reindexing their complete actual history carriers. -/
theorem sosPlanarEnlargedParts_diagonalShift (K : ℤ) (φ : PlanarFootprintReference)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    sosPlanarEnlargedCoefficientAt (planarHistory_referenceShift (K, K, K) φ) β Q =
      sosPlanarEnlargedCoefficientAt φ β Q ∧
    sosPlanarEnlargedThinCoefficientAt (planarHistory_referenceShift (K, K, K) φ) β Q =
      sosPlanarEnlargedThinCoefficientAt φ β Q ∧
    sosPlanarEnlargedFatCoefficientAt (planarHistory_referenceShift (K, K, K) φ) β Q =
      sosPlanarEnlargedFatCoefficientAt φ β Q := by
  let e := planarHistory_translationEquiv (K, K, K) φ
  have hI (h : SosFinitePlanarHistory φ) : (e h).summandIncluded β Q ↔ h.summandIncluded β Q :=
    planarHistory_shift_summandIncluded K h β Q
  have hT (h : SosFinitePlanarHistory φ) : (e h).summandThin β Q ↔ h.summandThin β Q :=
    planarHistory_shift_summandThin K h β Q
  have hE (h : SosFinitePlanarHistory φ) : (e h).excess = h.excess := (h.shift_excess (K, K, K)).2.2
  unfold sosPlanarEnlargedCoefficientAt sosPlanarEnlargedThinCoefficientAt sosPlanarEnlargedFatCoefficientAt
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [← e.tsum_eq]
    apply tsum_congr
    intro h
    simp only [hI, hT, hE]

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

### `planarHistory_shift_enlargedGraphIso`

```lean
def planarHistory_shift_enlargedGraphIso (K: ℤ) (h: SosFinitePlanarHistory φ) (β : ℝ):
 h.enlargedGraph β ≃g (h.shift (K, K, K)).enlargedGraph β
```

### `planarHistory_shift_summandIncluded`

```lean
theorem planarHistory_shift_summandIncluded (K: ℤ) (h: SosFinitePlanarHistory φ)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 (h.shift (K, K, K)).summandIncluded β Q ↔ h.summandIncluded β Q
```

### `planarHistory_shift_summandThin`

```lean
theorem planarHistory_shift_summandThin (K: ℤ) (h: SosFinitePlanarHistory φ)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 (h.shift (K, K, K)).summandThin β Q ↔ h.summandThin β Q
```

### `planarHistory_shift_contributingEquiv`

```lean
def planarHistory_shift_contributingEquiv (K: ℤ) (φ : PlanarFootprintReference)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 {h: SosFinitePlanarHistory φ // h.summandIncluded β Q} ≃
 {h: SosFinitePlanarHistory (planarHistory_referenceShift (K, K, K) φ) // h.summandIncluded β Q}
```

### `planarHistory_shift_contributingEquiv_data`

```lean
theorem planarHistory_shift_contributingEquiv_data (K: ℤ) (φ : PlanarFootprintReference)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex))
 (h: {h: SosFinitePlanarHistory φ // h.summandIncluded β Q}):
 (planarHistory_shift_contributingEquiv K φ β Q h).1.excess1 = h.1.excess1 ∧
 (planarHistory_shift_contributingEquiv K φ β Q h).1.excess2 = h.1.excess2 ∧
 ((planarHistory_shift_contributingEquiv K φ β Q h).1.summandThin β Q ↔ h.1.summandThin β Q)
```

### `sosPlanarEnlargedParts_diagonalShift`

```lean
theorem sosPlanarEnlargedParts_diagonalShift (K: ℤ) (φ : PlanarFootprintReference)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 sosPlanarEnlargedCoefficientAt (planarHistory_referenceShift (K, K, K) φ) β Q =
 sosPlanarEnlargedCoefficientAt φ β Q ∧
 sosPlanarEnlargedThinCoefficientAt (planarHistory_referenceShift (K, K, K) φ) β Q =
 sosPlanarEnlargedThinCoefficientAt φ β Q ∧
 sosPlanarEnlargedFatCoefficientAt (planarHistory_referenceShift (K, K, K) φ) β Q =
 sosPlanarEnlargedFatCoefficientAt φ β Q
```

-/
