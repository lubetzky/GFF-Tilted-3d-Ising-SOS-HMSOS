-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryShiftTests
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes

/-! # Full planar history tiles under physical translation

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. General translations act on
the actual planar tiles as well as their physical cube faces. Sorting
axes, owner labels and full transverse incidence slots are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {φ : PlanarFootprintReference}

/-- The exact planar edge translation induced by shifting physical spins. -/
def planarHistory_tileShift (v : Cube) : (HexVertex × HexVertex) ≃ (HexVertex × HexVertex) :=
  edgeTranslationEquiv (-diagProj v)

/-- Physical face translation and its actual lozenge translation commute. -/
theorem planarHistory_faceTile_shift_diagram (v : Cube) (q : OrientedReferenceFace) :
    SosFinitePlanarHistory.faceTile q =
      planarHistory_tileShift v (SosFinitePlanarHistory.faceTile (sosLocalityFaceShift v q)) := by
  change plaquetteEdge q.1.1 q.1.2 = translatedEdge (-diagProj v) (plaquetteEdge (q.1.1 + v) q.1.2)
  rw [← translatedEdge_plaquette, add_sub_cancel_right]

/-- Complete face-image sets translate without loss or multiplicity. -/
theorem planarHistory_faceTile_image_shiftPreimage (v : Cube) (A : Set OrientedReferenceFace) :
    SosFinitePlanarHistory.faceTile '' (sosLocalityFaceShift v ⁻¹' A) =
      planarHistory_tileShift v '' (SosFinitePlanarHistory.faceTile '' A) := by
  ext e
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨sosLocalityFaceShift v q, hq, rfl⟩, (planarHistory_faceTile_shift_diagram v q).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨(sosLocalityFaceShift v).symm q, by simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hq, ?_⟩
    simpa only [Equiv.apply_symm_apply] using planarHistory_faceTile_shift_diagram v ((sosLocalityFaceShift v).symm q)

/-- Every complete component tile carrier translates bijectively. -/
theorem planarHistory_translate_componentTiles (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    (h.shift v).componentTiles ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
      (h.componentTiles C).image (planarHistory_tileShift v) := by
  apply Finset.coe_injective
  simp only [SosFinitePlanarHistory.componentTiles, Finset.coe_image, Set.Finite.coe_toFinset]
  rw [planarHistory_shift_componentFootprint, planarHistory_faceTile_image_shiftPreimage]

/-- Every complete incidence slice translates with its actual displaced slot. -/
theorem planarHistory_translate_sliceTiles (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) :
    (h.shift v).sliceTiles (planarHistory_shift_defectEquiv v h d) p =
      (h.sliceTiles d (p.1 + axisPlanePoint (h.defectAxis d) v, p.2)).image (planarHistory_tileShift v) := by
  apply Finset.coe_injective
  simp only [SosFinitePlanarHistory.sliceTiles, Finset.coe_image, Set.Finite.coe_toFinset]
  rw [planarHistory_shift_sliceFaces, planarHistory_faceTile_image_shiftPreimage]

/-- Translation preserves the exact tile count of every finite carrier. -/
theorem planarHistory_tileShift_card (v : Cube) (Q : Finset (HexVertex × HexVertex)) :
    (Q.image (planarHistory_tileShift v)).card = Q.card :=
  Finset.card_image_of_injective _ (planarHistory_tileShift v).injective

/-- Retained incidences keep their component, normal, nonempty slot and
full source length test under arbitrary physical translations. -/
theorem planarHistory_translate_retainedSlice (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) (d : h.Defect) (p : Square × Fin 3) :
    (h.shift v).retainedSlice ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L
      (planarHistory_shift_defectEquiv v h d) p ↔
    h.retainedSlice C L d (p.1 + axisPlanePoint (h.defectAxis d) v, p.2) := by
  let g := planarHistory_shift_graphIso v h
  unfold SosFinitePlanarHistory.retainedSlice
  have hm : planarHistory_shift_defectEquiv v h d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp := by
    change g d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  rw [hm, planarHistory_shift_sliceSlots, planarHistory_translate_sliceTiles, planarHistory_tileShift_card]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryTranslationTiles

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_tileShift`

```lean
def planarHistory_tileShift (v: Cube): (HexVertex × HexVertex) ≃ (HexVertex × HexVertex)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceTile_shift_diagram`

```lean
theorem planarHistory_faceTile_shift_diagram (v: Cube) (q: OrientedReferenceFace):
 SosFinitePlanarHistory.faceTile q =
 planarHistory_tileShift v (SosFinitePlanarHistory.faceTile (sosLocalityFaceShift v q))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceTile_image_shiftPreimage`

```lean
theorem planarHistory_faceTile_image_shiftPreimage (v: Cube) (A: Set OrientedReferenceFace):
 SosFinitePlanarHistory.faceTile '' (sosLocalityFaceShift v ⁻¹' A) =
 planarHistory_tileShift v '' (SosFinitePlanarHistory.faceTile '' A)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_componentTiles`

```lean
theorem planarHistory_translate_componentTiles (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent):
 (h.shift v).componentTiles ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
 (h.componentTiles C).image (planarHistory_tileShift v)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_sliceTiles`

```lean
theorem planarHistory_translate_sliceTiles (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect) (p: Square × Fin 3):
 (h.shift v).sliceTiles (planarHistory_shift_defectEquiv v h d) p =
 (h.sliceTiles d (p.1 + axisPlanePoint (h.defectAxis d) v, p.2)).image (planarHistory_tileShift v)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tileShift_card`

```lean
theorem planarHistory_tileShift_card (v: Cube) (Q: Finset (HexVertex × HexVertex)):
 (Q.image (planarHistory_tileShift v)).card = Q.card
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_retainedSlice`

```lean
theorem planarHistory_translate_retainedSlice (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L: ℝ) (d: h.Defect) (p: Square × Fin 3):
 (h.shift v).retainedSlice ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L
 (planarHistory_shift_defectEquiv v h d) p ↔
 h.retainedSlice C L d (p.1 + axisPlanePoint (h.defectAxis d) v, p.2)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
