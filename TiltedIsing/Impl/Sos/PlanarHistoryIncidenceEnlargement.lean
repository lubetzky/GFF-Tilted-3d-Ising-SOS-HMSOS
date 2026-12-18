-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes

/-! # Reindexing the literal planar enlargement by its nonempty incidences

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. This is a reindexing of the
literal selected-slice construction, retaining exactly the original
component, slice-size test, tubes and uncovered remainder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (C : h.overlapGraph.ConnectedComponent)

/-- A nonempty incidence retains its actual slot-membership test. -/
theorem planarHistory_componentSlice_slot_mem (p : SosPlanarComponentSlice h C) :
    planarHistory_componentSliceSlot h p ∈ h.sliceSlots (planarHistory_componentSliceDefect h p) := by
  cases p with
  | inl p => exact (h.mem_sliceSlots_iff _ _ _).mpr p.2
  | inr p => exact (h.mem_sliceSlots_iff _ _ _).mpr p.2

/-- Every nonempty component slot has precisely its actual owner-labelled
incidence representative. -/
theorem planarHistory_componentSlice_exists (d : h.Defect) (v : Square × Fin 3)
    (hd : d ∈ C.supp) (hv : v ∈ h.sliceSlots d) :
    ∃ p : SosPlanarComponentSlice h C,
      planarHistory_componentSliceDefect h p = d ∧ planarHistory_componentSliceSlot h p = v := by
  cases d with
  | inl a => exact ⟨Sum.inl ⟨(⟨a, hd⟩, v), (h.mem_sliceSlots_iff _ _ _).mp hv⟩, rfl, rfl⟩
  | inr a => exact ⟨Sum.inr ⟨(⟨a, hd⟩, v), (h.mem_sliceSlots_iff _ _ _).mp hv⟩, rfl, rfl⟩

/-- The retained planar tiles reindex by all actual nonempty incidences. -/
theorem planarHistory_retainedSliceTiles_eq_incidenceUnion (L : ℝ) :
    h.retainedSliceTiles hS C L =
      ⋃ p : SosPlanarComponentSlice h C,
        ⋃ (_ : L ≤ ((planarHistory_componentSliceTiles h hS p).card : ℝ)),
          (planarHistory_componentSliceTiles h hS p : Set _) := by
  ext t
  constructor
  · intro ht
    obtain ⟨d, v, ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨hr, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨p, hd, hv⟩ := planarHistory_componentSlice_exists h C d v hr.1 hr.2.1
    refine Set.mem_iUnion₂.mpr ⟨p, ?_, ?_⟩
    · simpa only [planarHistory_componentSliceTiles, hd, hv] using hr.2.2
    · simpa only [planarHistory_componentSliceTiles, hd, hv] using ht
  · intro ht
    obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp ht
    exact Set.mem_iUnion₂.mpr ⟨planarHistory_componentSliceDefect h p,
      planarHistory_componentSliceSlot h p, Set.mem_iUnion.mpr
        ⟨⟨planarHistory_componentSlice_mem h p,
          planarHistory_componentSlice_slot_mem h C p, hp⟩, ht⟩⟩

/-- The actual tube union reindexes by precisely the same retained incidences. -/
theorem planarHistory_retainedTubes_eq_incidenceUnion (L R : ℝ) :
    (⋃ d, ⋃ v, ⋃ (_ : h.retainedSlice hS C L d v), h.sliceTube hS d v R) =
      ⋃ p : SosPlanarComponentSlice h C,
        ⋃ (_ : L ≤ ((planarHistory_componentSliceTiles h hS p).card : ℝ)),
          h.sliceTube hS (planarHistory_componentSliceDefect h p)
            (planarHistory_componentSliceSlot h p) R := by
  ext t
  constructor
  · intro ht
    obtain ⟨d, v, ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨hr, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨p, hd, hv⟩ := planarHistory_componentSlice_exists h C d v hr.1 hr.2.1
    refine Set.mem_iUnion₂.mpr ⟨p, ?_, ?_⟩
    · simpa only [planarHistory_componentSliceTiles, hd, hv] using hr.2.2
    · simpa only [hd, hv] using ht
  · intro ht
    obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp ht
    exact Set.mem_iUnion₂.mpr ⟨planarHistory_componentSliceDefect h p,
      planarHistory_componentSliceSlot h p, Set.mem_iUnion.mpr
        ⟨⟨planarHistory_componentSlice_mem h p,
          planarHistory_componentSlice_slot_mem h C p, hp⟩, ht⟩⟩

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

### `planarHistory_componentSlice_slot_mem`

```lean
theorem planarHistory_componentSlice_slot_mem (p: SosPlanarComponentSlice h C):
 planarHistory_componentSliceSlot h p ∈ h.sliceSlots (planarHistory_componentSliceDefect h p)
```

### `planarHistory_componentSlice_exists`

```lean
theorem planarHistory_componentSlice_exists (d: h.Defect) (v: Square × Fin 3)
 (hd: d ∈ C.supp) (hv: v ∈ h.sliceSlots d):
 ∃ p: SosPlanarComponentSlice h C,
 planarHistory_componentSliceDefect h p = d ∧ planarHistory_componentSliceSlot h p = v
```

### `planarHistory_retainedSliceTiles_eq_incidenceUnion`

```lean
theorem planarHistory_retainedSliceTiles_eq_incidenceUnion (L: ℝ):
 h.retainedSliceTiles hS C L =
 ⋃ p: SosPlanarComponentSlice h C,
 ⋃ (_ : L ≤ ((planarHistory_componentSliceTiles h hS p).card: ℝ)),
 (planarHistory_componentSliceTiles h hS p: Set _)
```

### `planarHistory_retainedTubes_eq_incidenceUnion`

```lean
theorem planarHistory_retainedTubes_eq_incidenceUnion (L R: ℝ):
 (⋃ d, ⋃ v, ⋃ (_ : h.retainedSlice hS C L d v), h.sliceTube hS d v R) =
 ⋃ p: SosPlanarComponentSlice h C,
 ⋃ (_ : L ≤ ((planarHistory_componentSliceTiles h hS p).card: ℝ)),
 h.sliceTube hS (planarHistory_componentSliceDefect h p)
 (planarHistory_componentSliceSlot h p) R
```

-/
