-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryShiftGraph

/-! # Intrinsic incidence slices under diagonal lift changes

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Slot translation is retained explicitly for
each actual sorting axis, while the complete planar lozenge slice and
its length test are unchanged by the diagonal lift choice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {φ : PlanarFootprintReference}

/-- Full oriented reference-face membership commutes with physical translation. -/
theorem planarHistory_shift_referenceFaces (v : Cube) (σ : Cube → Bool) :
    orientedReferenceFaces (sosLocalitySpinShift v σ) =
      sosLocalityFaceShift v ⁻¹' orientedReferenceFaces σ := by
  ext q
  change (_ ≠ _ ∧ _ = _) ↔ (_ ≠ _ ∧ _ = _)
  simp only [sosLocalitySpinShift, sosLocalityFaceShift, Equiv.coe_fn_mk, add_right_comm]

/-- The source cover faces retain every full outer/common-inner slice. -/
theorem planarHistory_shift_coverFaces (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) :
    (h.shift v).coverFaces (planarHistory_shift_defectEquiv v h d) =
      sosLocalityFaceShift v ⁻¹' h.coverFaces d := by
  cases d with
  | inl a => exact planarHistory_shift_outerFootprint v h a
  | inr a =>
    change (h.shift v).innerFootprint (planarHistory_shift_innerEquiv v h a) ∩
      orientedReferenceFaces (sosLocalitySpinShift v φ.spin) = _
    rw [planarHistory_shift_innerFootprint, planarHistory_shift_referenceFaces]
    rfl

/-- Translation preserves the actual sorting-axis stage label. -/
theorem planarHistory_shift_defectAxis (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) :
    (h.shift v).defectAxis (planarHistory_shift_defectEquiv v h d) = h.defectAxis d := by
  cases d <;> rfl

/-- Every physical incidence slice translates with its own transverse slot. -/
theorem planarHistory_shift_sliceFaces (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) :
    (h.shift v).sliceFaces (planarHistory_shift_defectEquiv v h d) p.1 p.2 =
      sosLocalityFaceShift v ⁻¹' h.sliceFaces d
        (p.1 + axisPlanePoint (h.defectAxis d) v) p.2 := by
  unfold SosFinitePlanarHistory.sliceFaces
  rw [planarHistory_shift_coverFaces, planarHistory_shift_defectAxis]
  ext q
  have hp : axisPlanePoint (h.defectAxis d) (sosLocalityFaceShift v q).1.1 =
      axisPlanePoint (h.defectAxis d) q.1.1 + axisPlanePoint (h.defectAxis d) v :=
    (axisProjection _).map_add _ _
  change (sosLocalityFaceShift v q ∈ h.coverFaces d ∧ q.1.2 = p.2 ∧
    axisPlanePoint (h.defectAxis d) q.1.1 = p.1) ↔
    (sosLocalityFaceShift v q ∈ h.coverFaces d ∧ q.1.2 = p.2 ∧
      axisPlanePoint (h.defectAxis d) (sosLocalityFaceShift v q).1.1 =
        p.1 + axisPlanePoint (h.defectAxis d) v)
  rw [hp, add_left_inj]

/-- The complete planar slice lozenges retain their cardinality under
a diagonal lift change, with their actual slot displacement explicit. -/
theorem planarHistory_shift_sliceTiles (K : ℤ) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) :
    (h.shift (K, K, K)).sliceTiles (planarHistory_shift_defectEquiv (K, K, K) h d) p =
      h.sliceTiles d (p.1 + axisPlanePoint (h.defectAxis d) (K, K, K), p.2) := by
  apply Finset.coe_injective
  simp only [SosFinitePlanarHistory.sliceTiles, Finset.coe_image, Set.Finite.coe_toFinset]
  rw [planarHistory_shift_sliceFaces, planarHistory_faceTile_image_diagonalPreimage]

/-- The exact nonempty-slot test is invariant under the same translation. -/
theorem planarHistory_shift_sliceSlots (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) :
    p ∈ (h.shift v).sliceSlots (planarHistory_shift_defectEquiv v h d) ↔
      (p.1 + axisPlanePoint (h.defectAxis d) v, p.2) ∈ h.sliceSlots d := by
  rcases p with ⟨p, j⟩
  rw [SosFinitePlanarHistory.mem_sliceSlots_iff, SosFinitePlanarHistory.mem_sliceSlots_iff,
    planarHistory_shift_sliceFaces v h d (p, j)]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨sosLocalityFaceShift v q, hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨(sosLocalityFaceShift v).symm q, by simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hq⟩

/-- The source retained-slice test retains component membership,
nonemptiness and its exact planar lozenge count. -/
theorem planarHistory_shift_retainedSlice (K : ℤ) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) (d : h.Defect) (p : Square × Fin 3) :
    (h.shift (K, K, K)).retainedSlice
      ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L
      (planarHistory_shift_defectEquiv (K, K, K) h d) p ↔
    h.retainedSlice C L d (p.1 + axisPlanePoint (h.defectAxis d) (K, K, K), p.2) := by
  let g := planarHistory_shift_graphIso (K, K, K) h
  unfold SosFinitePlanarHistory.retainedSlice
  have hm : planarHistory_shift_defectEquiv (K, K, K) h d ∈ (g.connectedComponentEquiv C).supp ↔
      d ∈ C.supp := by
    change g d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  rw [hm, planarHistory_shift_sliceSlots, planarHistory_shift_sliceTiles]

/-- Positive-area slice tubes use the same original tiling and identical
center tiles after a diagonal lift change. -/
theorem planarHistory_shift_sliceTube (K : ℤ) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) (p : Square × Fin 3) (R : ℝ) :
    (h.shift (K, K, K)).sliceTube (planarHistory_shift_defectEquiv (K, K, K) h d) p R =
      h.sliceTube d (p.1 + axisPlanePoint (h.defectAxis d) (K, K, K), p.2) R := by
  unfold SosFinitePlanarHistory.sliceTube
  rw [planarHistory_shift_sliceTiles]
  change tilingClosure (surfacePlaquetteImage (sosLocalitySpinShift (K, K, K) φ.spin)) _ = _
  rw [sosLocalitySpinShift_surfaceImage_diagonal]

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

### `planarHistory_shift_referenceFaces`

```lean
theorem planarHistory_shift_referenceFaces (v: Cube) (σ : Cube → Bool):
 orientedReferenceFaces (sosLocalitySpinShift v σ) =
 sosLocalityFaceShift v ⁻¹' orientedReferenceFaces σ
```

### `planarHistory_shift_coverFaces`

```lean
theorem planarHistory_shift_coverFaces (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect):
 (h.shift v).coverFaces (planarHistory_shift_defectEquiv v h d) =
 sosLocalityFaceShift v ⁻¹' h.coverFaces d
```

### `planarHistory_shift_defectAxis`

```lean
theorem planarHistory_shift_defectAxis (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect):
 (h.shift v).defectAxis (planarHistory_shift_defectEquiv v h d) = h.defectAxis d
```

### `planarHistory_shift_sliceFaces`

```lean
theorem planarHistory_shift_sliceFaces (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect) (p: Square × Fin 3):
 (h.shift v).sliceFaces (planarHistory_shift_defectEquiv v h d) p.1 p.2 =
 sosLocalityFaceShift v ⁻¹' h.sliceFaces d
 (p.1 + axisPlanePoint (h.defectAxis d) v) p.2
```

### `planarHistory_shift_sliceTiles`

```lean
theorem planarHistory_shift_sliceTiles (K: ℤ) (h: SosFinitePlanarHistory φ)
 (d: h.Defect) (p: Square × Fin 3):
 (h.shift (K, K, K)).sliceTiles (planarHistory_shift_defectEquiv (K, K, K) h d) p =
 h.sliceTiles d (p.1 + axisPlanePoint (h.defectAxis d) (K, K, K), p.2)
```

### `planarHistory_shift_sliceSlots`

```lean
theorem planarHistory_shift_sliceSlots (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect) (p: Square × Fin 3):
 p ∈ (h.shift v).sliceSlots (planarHistory_shift_defectEquiv v h d) ↔
 (p.1 + axisPlanePoint (h.defectAxis d) v, p.2) ∈ h.sliceSlots d
```

### `planarHistory_shift_retainedSlice`

```lean
theorem planarHistory_shift_retainedSlice (K: ℤ) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent) (L: ℝ) (d: h.Defect) (p: Square × Fin 3):
 (h.shift (K, K, K)).retainedSlice
 ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) L
 (planarHistory_shift_defectEquiv (K, K, K) h d) p ↔
 h.retainedSlice C L d (p.1 + axisPlanePoint (h.defectAxis d) (K, K, K), p.2)
```

### `planarHistory_shift_sliceTube`

```lean
theorem planarHistory_shift_sliceTube (K: ℤ) (h: SosFinitePlanarHistory φ)
 (d: h.Defect) (p: Square × Fin 3) (R: ℝ):
 (h.shift (K, K, K)).sliceTube (planarHistory_shift_defectEquiv (K, K, K) h d) p R =
 h.sliceTube d (p.1 + axisPlanePoint (h.defectAxis d) (K, K, K), p.2) R
```

-/
