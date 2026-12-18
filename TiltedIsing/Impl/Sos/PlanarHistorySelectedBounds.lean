-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTubeBounds

/-! # Uniform centroid control of the literal selected-pattern union

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every selected tile is
an original footprint tile or comes from a tube around a retained slice
of that footprint. Full incidences are preserved throughout the bound.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference} (h : SosFinitePlanarHistory φ)

/-- Every complete physical component tile is in the original planar tiling. -/
theorem componentTiles_subset_tiling (C : h.overlapGraph.ConnectedComponent) :
    (↑(h.componentTiles C) : Set (HexVertex × HexVertex)) ⊆ φ.tiling := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  have hqc := (h.componentFootprint_finite C).mem_toFinset.mp hq
  have hqφ := h.footprint_subset (h.footprint_eq_components ▸ Set.mem_iUnion.mpr ⟨C, hqc⟩)
  exact ⟨⟨q.1, (orientedReferenceFace_positive_of_monotone φ.spin
    (planarHistory_reference_orders φ) q hqφ).2⟩, rfl⟩

/-- A retained incidence keeps every one of its center tiles inside the
actual component footprint. -/
theorem retainedSliceTiles_subset_component (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (d : h.Defect) (p : Square × Fin 3) (hp : h.retainedSlice C L d p) :
    (↑(h.sliceTiles d p) : Set (HexVertex × HexVertex)) ⊆ (↑(h.componentTiles C) : Set (HexVertex × HexVertex)) := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  have hq' := (h.sliceFaces_finite d p.1 p.2).mem_toFinset.mp hq
  apply Finset.mem_image.mpr
  refine ⟨q, (h.componentFootprint_finite C).mem_toFinset.mpr ?_, rfl⟩
  rw [h.componentFootprint_eq_slices]
  exact Set.mem_iUnion₂.mpr ⟨d, hp.1, Set.mem_iUnion₂.mpr ⟨p.1, p.2, hq'⟩⟩

/-- The selected pattern remains in the original tiling and in the fixed
centroid ball enlarged by the actual tube radius and ten lattice units. -/
theorem selectedPattern_centroid_bounds (β : ℝ) (hR : 0 ≤ historyRadius β)
    (center : DiagonalPoint) (r : ℝ) (C : h.overlapGraph.ConnectedComponent)
    (hb : ∀ a ∈ h.componentTiles C,
      periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (e : HexVertex × HexVertex) (he : e ∈ h.selectedPattern β C) :
    e ∈ φ.tiling ∧
      periodDistance true (triangleCenter e.1) center ≤ r + historyRadius β + 10 ∧
      periodDistance true (triangleCenter e.2) center ≤ r + historyRadius β + 10 := by
  have hbase (he : e ∈ h.componentTiles C) : e ∈ φ.tiling ∧
      periodDistance true (triangleCenter e.1) center ≤ r + historyRadius β + 10 ∧
      periodDistance true (triangleCenter e.2) center ≤ r + historyRadius β + 10 := by
    have hh := hb e he
    exact ⟨h.componentTiles_subset_tiling C he, by linarith [hh.1], by linarith [hh.2]⟩
  unfold selectedPattern at he
  split_ifs at he
  · exact hbase he
  · rcases he with he | he
    · obtain ⟨d, he⟩ := Set.mem_iUnion.mp he
      obtain ⟨p, hp, he⟩ := Set.mem_iUnion₂.mp he
      have hsub := h.retainedSliceTiles_subset_component C (historyLength β) d p hp
      have hJ := hsub.trans (h.componentTiles_subset_tiling C)
      have hh := planarHistory_tube_centroid_bounds φ (h.sliceTiles d p) hJ center r
        (historyRadius β) (fun a ha => (hb a (hsub ha)).1) e he
      exact ⟨he.1, by linarith [hh.1], hh.2.le⟩
    · exact hbase he.1

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySelectedBounds

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `componentTiles_subset_tiling`

```lean
theorem componentTiles_subset_tiling (C: h.overlapGraph.ConnectedComponent):
 (↑(h.componentTiles C): Set (HexVertex × HexVertex)) ⊆ φ.tiling
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `retainedSliceTiles_subset_component`

```lean
theorem retainedSliceTiles_subset_component (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (d: h.Defect) (p: Square × Fin 3) (hp: h.retainedSlice C L d p):
 (↑(h.sliceTiles d p): Set (HexVertex × HexVertex)) ⊆ (↑(h.componentTiles C): Set (HexVertex × HexVertex))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `selectedPattern_centroid_bounds`

```lean
theorem selectedPattern_centroid_bounds (β : ℝ) (hR: 0 ≤ historyRadius β)
 (center: DiagonalPoint) (r: ℝ) (C: h.overlapGraph.ConnectedComponent)
 (hb: ∀ a ∈ h.componentTiles C,
 periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (e: HexVertex × HexVertex) (he: e ∈ h.selectedPattern β C):
 e ∈ φ.tiling ∧
 periodDistance true (triangleCenter e.1) center ≤ r + historyRadius β + 10 ∧
 periodDistance true (triangleCenter e.2) center ≤ r + historyRadius β + 10
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
