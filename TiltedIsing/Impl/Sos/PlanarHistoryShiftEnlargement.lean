-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryShiftSlices

/-! # Literal planar selected patterns under a diagonal lift change

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Actual owner and transverse
slot bijections reindex every retained tube and uncovered remainder.
Neither high/low decisions nor row representatives are assumed invariant.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {φ : PlanarFootprintReference}

/-- Physical translation of the slot-normal index in its own sorting plane. -/
def planarHistory_slotShift (v : Cube) (i : Fin 3) : Square × Fin 3 ≃ Square × Fin 3 :=
  Equiv.prodCongr (Equiv.addRight (axisPlanePoint i v)) (Equiv.refl _)

/-- The full retained planar tile union is unchanged under a diagonal shift. -/
theorem planarHistory_shift_retainedSliceTiles (K : ℤ) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) :
    (h.shift (K, K, K)).retainedSliceTiles
      ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L =
    h.retainedSliceTiles C L := by
  unfold SosFinitePlanarHistory.retainedSliceTiles
  rw [← (planarHistory_shift_defectEquiv (K, K, K) h).surjective.iUnion_comp]
  simp only [planarHistory_shift_retainedSlice, planarHistory_shift_sliceTiles]
  apply Set.iUnion_congr
  intro d
  let e := planarHistory_slotShift (K, K, K) (h.defectAxis d)
  change (⋃ p, ⋃ (_ : h.retainedSlice C L d (e p)), (↑(h.sliceTiles d (e p)) : Set (HexVertex × HexVertex))) = _
  exact e.surjective.iUnion_comp (fun p =>
    ⋃ (_ : h.retainedSlice C L d p), (h.sliceTiles d p : Set (HexVertex × HexVertex)))

/-- All retained positive-area tube closures reindex by the actual owner
and actual translated slot, including repeated incidence representations. -/
theorem planarHistory_shift_retainedTubes (K : ℤ) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) :
    (⋃ d, ⋃ p, ⋃ (_ : (h.shift (K, K, K)).retainedSlice
      ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L d p),
        (h.shift (K, K, K)).sliceTube d p R) =
    ⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R := by
  rw [← (planarHistory_shift_defectEquiv (K, K, K) h).surjective.iUnion_comp]
  simp only [planarHistory_shift_retainedSlice, planarHistory_shift_sliceTube]
  apply Set.iUnion_congr
  intro d
  let e := planarHistory_slotShift (K, K, K) (h.defectAxis d)
  change (⋃ p, ⋃ (_ : h.retainedSlice C L d (e p)), h.sliceTube d (e p) R) = _
  exact e.surjective.iUnion_comp (fun p =>
    ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R)

/-- The literal retained-tube and uncovered-remainder enlargement is
independent of the common diagonal physical lift. -/
theorem planarHistory_shift_sliceEnlargement (K : ℤ) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) :
    (h.shift (K, K, K)).sliceEnlargement
      ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L R =
    h.sliceEnlargement C L R := by
  unfold SosFinitePlanarHistory.sliceEnlargement
  rw [planarHistory_shift_retainedTubes, planarHistory_shift_componentTiles,
    planarHistory_shift_retainedSliceTiles]

/-- The actual high/low choice gives identical literal planar selected
component patterns, without a separately assumed branch-test identity. -/
theorem planarHistory_shift_selectedPattern (K : ℤ) (h : SosFinitePlanarHistory φ)
    (β : ℝ) (C : h.overlapGraph.ConnectedComponent) :
    (h.shift (K, K, K)).selectedPattern β
      ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) =
    h.selectedPattern β C := by
  unfold SosFinitePlanarHistory.selectedPattern
  rw [planarHistory_shift_componentTiles, planarHistory_shift_componentExcess,
    planarHistory_shift_sliceEnlargement]

/-- The exact intrinsic high-excess mass is independent of diagonal lift. -/
theorem planarHistory_shift_highExcessMass (K : ℤ) (h : SosFinitePlanarHistory φ) (β : ℝ) :
    (h.shift (K, K, K)).highExcessMass β = h.highExcessMass β := by
  let e := (planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv
  unfold SosFinitePlanarHistory.highExcessMass
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro C _
  rw [planarHistory_shift_componentTiles, planarHistory_shift_componentExcess]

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

### `planarHistory_slotShift`

```lean
def planarHistory_slotShift (v: Cube) (i: Fin 3): Square × Fin 3 ≃ Square × Fin 3
```

### `planarHistory_shift_retainedSliceTiles`

```lean
theorem planarHistory_shift_retainedSliceTiles (K: ℤ) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L: ℝ):
 (h.shift (K, K, K)).retainedSliceTiles
 ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L =
 h.retainedSliceTiles C L
```

### `planarHistory_shift_retainedTubes`

```lean
theorem planarHistory_shift_retainedTubes (K: ℤ) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L R: ℝ):
 (⋃ d, ⋃ p, ⋃ (_ : (h.shift (K, K, K)).retainedSlice
 ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L d p),
 (h.shift (K, K, K)).sliceTube d p R) =
 ⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R
```

### `planarHistory_shift_sliceEnlargement`

```lean
theorem planarHistory_shift_sliceEnlargement (K: ℤ) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L R: ℝ):
 (h.shift (K, K, K)).sliceEnlargement
 ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L R =
 h.sliceEnlargement C L R
```

### `planarHistory_shift_selectedPattern`

```lean
theorem planarHistory_shift_selectedPattern (K: ℤ) (h: SosFinitePlanarHistory φ)
 (β : ℝ) (C: h.overlapGraph.ConnectedComponent):
 (h.shift (K, K, K)).selectedPattern β
 ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) =
 h.selectedPattern β C
```

### `planarHistory_shift_highExcessMass`

```lean
theorem planarHistory_shift_highExcessMass (K: ℤ) (h: SosFinitePlanarHistory φ) (β : ℝ):
 (h.shift (K, K, K)).highExcessMass β = h.highExcessMass β
```

-/
