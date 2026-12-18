-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTubes

/-! # Translation of the literal full-incidence planar enlargement

§3.2.5 [`sec:sos-mixed-coefficients`]; §4.2 [`sec:sos-canonical`]. Actual owner and slot
bijections reindex the retained tube and tile unions. Exact set removal
and the high/low test retain every source component and energy.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {φ : PlanarFootprintReference}

/-- The complete retained-tile union translates as an actual planar set. -/
theorem planarHistory_translate_retainedSliceTiles (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) :
    (h.shift v).retainedSliceTiles ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L =
      planarHistory_tileShift v '' h.retainedSliceTiles C L := by
  unfold SosFinitePlanarHistory.retainedSliceTiles
  rw [← (planarHistory_shift_defectEquiv v h).surjective.iUnion_comp]
  simp only [planarHistory_translate_retainedSlice, planarHistory_translate_sliceTiles,
    Finset.coe_image, Set.image_iUnion]
  apply Set.iUnion_congr
  intro d
  let e := planarHistory_slotShift v (h.defectAxis d)
  change (⋃ p, ⋃ (_ : h.retainedSlice C L d (e p)), planarHistory_tileShift v ''
    (↑(h.sliceTiles d (e p)) : Set (HexVertex × HexVertex))) = _
  exact e.surjective.iUnion_comp (fun p =>
    ⋃ (_ : h.retainedSlice C L d p), planarHistory_tileShift v '' (h.sliceTiles d p : Set (HexVertex × HexVertex)))

/-- Every retained tube translates with the full owner and slot unions. -/
theorem planarHistory_translate_retainedTubes (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) :
    (⋃ d, ⋃ p, ⋃ (_ : (h.shift v).retainedSlice
      ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L d p),
        (h.shift v).sliceTube d p R) =
      planarHistory_tileShift v '' (⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R) := by
  rw [← (planarHistory_shift_defectEquiv v h).surjective.iUnion_comp]
  simp only [planarHistory_translate_retainedSlice, planarHistory_translate_sliceTube, Set.image_iUnion]
  apply Set.iUnion_congr
  intro d
  let e := planarHistory_slotShift v (h.defectAxis d)
  change (⋃ p, ⋃ (_ : h.retainedSlice C L d (e p)), planarHistory_tileShift v '' h.sliceTube d (e p) R) = _
  exact e.surjective.iUnion_comp (fun p =>
    ⋃ (_ : h.retainedSlice C L d p), planarHistory_tileShift v '' h.sliceTube d p R)

/-- The actual tube union and uncovered remainder commute with translation. -/
theorem planarHistory_translate_sliceEnlargement (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) :
    (h.shift v).sliceEnlargement ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L R =
      planarHistory_tileShift v '' h.sliceEnlargement C L R := by
  unfold SosFinitePlanarHistory.sliceEnlargement
  rw [planarHistory_translate_retainedTubes, planarHistory_translate_componentTiles,
    planarHistory_translate_retainedSliceTiles, Finset.coe_image,
    ← Set.image_sdiff (planarHistory_tileShift v).injective, ← Set.image_union]

/-- Both actual high/low branches translate with the full selected pattern. -/
theorem planarHistory_translate_selectedPattern (v : Cube) (h : SosFinitePlanarHistory φ)
    (β : ℝ) (C : h.overlapGraph.ConnectedComponent) :
    (h.shift v).selectedPattern β ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
      planarHistory_tileShift v '' h.selectedPattern β C := by
  unfold SosFinitePlanarHistory.selectedPattern
  rw [planarHistory_translate_componentTiles, planarHistory_tileShift_card, planarHistory_shift_componentExcess]
  split_ifs
  · exact Finset.coe_image
  · exact planarHistory_translate_sliceEnlargement v h C _ _

/-- The complete high-excess component mass is translation invariant. -/
theorem planarHistory_translate_highExcessMass (v : Cube) (h : SosFinitePlanarHistory φ) (β : ℝ) :
    (h.shift v).highExcessMass β = h.highExcessMass β := by
  let e := (planarHistory_shift_graphIso v h).connectedComponentEquiv
  unfold SosFinitePlanarHistory.highExcessMass
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro C _
  rw [planarHistory_translate_componentTiles, planarHistory_tileShift_card, planarHistory_shift_componentExcess]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryTranslationEnlargement

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_translate_retainedSliceTiles`

```lean
theorem planarHistory_translate_retainedSliceTiles (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L: ℝ):
 (h.shift v).retainedSliceTiles ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L =
 planarHistory_tileShift v '' h.retainedSliceTiles C L
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_retainedTubes`

```lean
theorem planarHistory_translate_retainedTubes (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L R: ℝ):
 (⋃ d, ⋃ p, ⋃ (_ : (h.shift v).retainedSlice
 ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L d p),
 (h.shift v).sliceTube d p R) =
 planarHistory_tileShift v '' (⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_sliceEnlargement`

```lean
theorem planarHistory_translate_sliceEnlargement (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L R: ℝ):
 (h.shift v).sliceEnlargement ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) L R =
 planarHistory_tileShift v '' h.sliceEnlargement C L R
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_selectedPattern`

```lean
theorem planarHistory_translate_selectedPattern (v: Cube) (h: SosFinitePlanarHistory φ)
 (β : ℝ) (C: h.overlapGraph.ConnectedComponent):
 (h.shift v).selectedPattern β ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
 planarHistory_tileShift v '' h.selectedPattern β C
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_highExcessMass`

```lean
theorem planarHistory_translate_highExcessMass (v: Cube) (h: SosFinitePlanarHistory φ) (β : ℝ):
 (h.shift v).highExcessMass β = h.highExcessMass β
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
