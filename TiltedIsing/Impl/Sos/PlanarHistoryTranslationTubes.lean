-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTiles

/-! # Complete center-carrier tube closure under physical translation

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Positive-area closure uses
the whole actual finite incidence slice and commutes with translation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Translate an arbitrary full finite center-tile carrier, not merely
an independently chosen straight-row representative. -/
theorem planarHistory_ballUnion_translate_mem (t : HexCoord)
    (J : Finset (HexVertex × HexVertex)) (R : ℝ) (x : DiagonalPoint) :
    x + realHex t ∈ triangularBallUnion
      (lozengeCenter '' (↑(J.image (translatedEdge t)) : Set (HexVertex × HexVertex))) R ↔
    x ∈ triangularBallUnion (lozengeCenter '' (J : Set _)) R := by
  simp only [triangularBallUnion, Finset.coe_image, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hx⟩
    rw [lozengeCenter_translate] at hx
    exact ⟨lozengeCenter e, ⟨e, he, rfl⟩, (triangularBall_translate_mem t x _ R).mp hx⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    refine ⟨lozengeCenter (translatedEdge t e), ⟨_, ⟨e, he, rfl⟩, rfl⟩, ?_⟩
    rw [lozengeCenter_translate]
    exact (triangularBall_translate_mem t x _ R).mpr hx

/-- The actual full positive-area tube membership is translation covariant. -/
theorem planarHistory_tube_translate_mem (v : Cube) (φ : PlanarFootprintReference)
    (J : Finset (HexVertex × HexVertex)) (R : ℝ) (e : HexVertex × HexVertex) :
    planarHistory_tileShift v e ∈ tilingClosure (planarHistory_referenceShift v φ).tiling
      (triangularBallUnion (lozengeCenter '' (↑(J.image (planarHistory_tileShift v)) : Set (HexVertex × HexVertex))) R) ↔
    e ∈ tilingClosure φ.tiling (triangularBallUnion (lozengeCenter '' (J : Set _)) R) := by
  let t := -diagProj v
  change translatedEdge t e ∈ tilingClosure (latticeShiftReference v φ).tiling
      (triangularBallUnion (lozengeCenter '' (↑(J.image (translatedEdge t)) : Set (HexVertex × HexVertex))) R) ↔ _
  rw [mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ _),
    mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ _), latticeShiftReference_tiling]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x, hxe, hx⟩
    refine ⟨x - realHex t, ?_, ?_⟩
    · exact (lozengeRegion_translate_mem t e _).mp (by simpa only [sub_add_cancel] using hxe)
    · exact (planarHistory_ballUnion_translate_mem t J R _).mp (by simpa only [sub_add_cancel] using hx)
  · rintro ⟨x, hxe, hx⟩
    exact ⟨x + realHex t, (lozengeRegion_translate_mem t e x).mpr hxe,
      (planarHistory_ballUnion_translate_mem t J R x).mpr hx⟩

/-- Tube set equality retains all complete incidence-center multiplicities
until the final actual tile union, as in the source definition. -/
theorem planarHistory_tube_translate (v : Cube) (φ : PlanarFootprintReference)
    (J : Finset (HexVertex × HexVertex)) (R : ℝ) :
    tilingClosure (planarHistory_referenceShift v φ).tiling
      (triangularBallUnion (lozengeCenter '' (↑(J.image (planarHistory_tileShift v)) : Set (HexVertex × HexVertex))) R) =
    planarHistory_tileShift v '' tilingClosure φ.tiling (triangularBallUnion (lozengeCenter '' (J : Set _)) R) := by
  ext e
  constructor
  · intro he
    refine ⟨(planarHistory_tileShift v).symm e, ?_, (planarHistory_tileShift v).apply_symm_apply e⟩
    apply (planarHistory_tube_translate_mem v φ J R _).mp
    simpa only [Equiv.apply_symm_apply] using he
  · rintro ⟨e, he, rfl⟩
    exact (planarHistory_tube_translate_mem v φ J R e).mpr he

/-- Every actual retained incidence tube translates with its own full
center carrier and displaced transverse slot. -/
theorem planarHistory_translate_sliceTube {φ : PlanarFootprintReference}
    (v : Cube) (h : SosFinitePlanarHistory φ) (d : h.Defect) (p : Square × Fin 3) (R : ℝ) :
    (h.shift v).sliceTube (planarHistory_shift_defectEquiv v h d) p R =
      planarHistory_tileShift v '' h.sliceTube d (p.1 + axisPlanePoint (h.defectAxis d) v, p.2) R := by
  unfold SosFinitePlanarHistory.sliceTube
  rw [planarHistory_translate_sliceTiles]
  exact planarHistory_tube_translate v φ _ R

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryTranslationTubes

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_ballUnion_translate_mem`

```lean
theorem planarHistory_ballUnion_translate_mem (t: HexCoord)
 (J: Finset (HexVertex × HexVertex)) (R: ℝ) (x: DiagonalPoint):
 x + realHex t ∈ triangularBallUnion
 (lozengeCenter '' (↑(J.image (translatedEdge t)): Set (HexVertex × HexVertex))) R ↔
 x ∈ triangularBallUnion (lozengeCenter '' (J: Set _)) R
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tube_translate_mem`

```lean
theorem planarHistory_tube_translate_mem (v: Cube) (φ : PlanarFootprintReference)
 (J: Finset (HexVertex × HexVertex)) (R: ℝ) (e: HexVertex × HexVertex):
 planarHistory_tileShift v e ∈ tilingClosure (planarHistory_referenceShift v φ).tiling
 (triangularBallUnion (lozengeCenter '' (↑(J.image (planarHistory_tileShift v)): Set (HexVertex × HexVertex))) R) ↔
 e ∈ tilingClosure φ.tiling (triangularBallUnion (lozengeCenter '' (J: Set _)) R)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tube_translate`

```lean
theorem planarHistory_tube_translate (v: Cube) (φ : PlanarFootprintReference)
 (J: Finset (HexVertex × HexVertex)) (R: ℝ):
 tilingClosure (planarHistory_referenceShift v φ).tiling
 (triangularBallUnion (lozengeCenter '' (↑(J.image (planarHistory_tileShift v)): Set (HexVertex × HexVertex))) R) =
 planarHistory_tileShift v '' tilingClosure φ.tiling (triangularBallUnion (lozengeCenter '' (J: Set _)) R)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_sliceTube`

```lean
theorem planarHistory_translate_sliceTube {φ : PlanarFootprintReference}
 (v: Cube) (h: SosFinitePlanarHistory φ) (d: h.Defect) (p: Square × Fin 3) (R: ℝ):
 (h.shift v).sliceTube (planarHistory_shift_defectEquiv v h d) p R =
 planarHistory_tileShift v '' h.sliceTube d (p.1 + axisPlanePoint (h.defectAxis d) v, p.2) R
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
