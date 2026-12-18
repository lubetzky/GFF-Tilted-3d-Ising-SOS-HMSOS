-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryShiftFootprints
public import TiltedIsing.Impl.Sos.SmallLocalityDiagonalTranslation

/-! # Intrinsic component transport and diagonal lift invariance

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Physical translation identifies the complete
base component decomposition. Diagonal shifts leave the actual planar
lozenge footprints and their cardinalities unchanged.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {φ : PlanarFootprintReference}

/-- Translate both actual stage-labelled intrinsic member carriers. -/
def planarHistory_shift_defectEquiv (v : Cube) (h : SosFinitePlanarHistory φ) :
    h.Defect ≃ (h.shift v).Defect :=
  Equiv.sumCongr (planarHistory_shift_outerEquiv v h) (planarHistory_shift_innerEquiv v h)

/-- Every complete assigned footprint is inverse-translated. -/
theorem planarHistory_shift_assignedFootprint (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) :
    (h.shift v).assignedFootprint (planarHistory_shift_defectEquiv v h d) =
      sosLocalityFaceShift v ⁻¹' h.assignedFootprint d := by
  cases d with
  | inl a => exact planarHistory_shift_outerFootprint v h a
  | inr a => exact planarHistory_shift_carriedFootprint v h a

/-- Translation preserves the actual full carried-overlap graph. -/
def planarHistory_shift_graphIso (v : Cube) (h : SosFinitePlanarHistory φ) :
    h.overlapGraph ≃g (h.shift v).overlapGraph where
  toEquiv := planarHistory_shift_defectEquiv v h
  map_rel_iff' := by
    intro a b
    change (planarHistory_shift_defectEquiv v h a ≠ planarHistory_shift_defectEquiv v h b ∧
      ((h.shift v).assignedFootprint (planarHistory_shift_defectEquiv v h a) ∩
       (h.shift v).assignedFootprint (planarHistory_shift_defectEquiv v h b)).Nonempty) ↔
      (a ≠ b ∧ (h.assignedFootprint a ∩ h.assignedFootprint b).Nonempty)
    rw [(planarHistory_shift_defectEquiv v h).injective.ne_iff,
      planarHistory_shift_assignedFootprint, planarHistory_shift_assignedFootprint]
    constructor
    · rintro ⟨hne, q, hq⟩
      exact ⟨hne, sosLocalityFaceShift v q, hq⟩
    · rintro ⟨hne, q, hq⟩
      refine ⟨hne, (sosLocalityFaceShift v).symm q, ?_⟩
      simpa only [Set.mem_inter_iff, Set.mem_preimage, Equiv.apply_symm_apply] using hq

/-- Complete component footprints are translated, preserving all actual owners. -/
theorem planarHistory_shift_componentFootprint (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    (h.shift v).componentFootprint ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
      sosLocalityFaceShift v ⁻¹' h.componentFootprint C := by
  let g := planarHistory_shift_graphIso v h
  ext q
  simp only [SosFinitePlanarHistory.componentFootprint, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨d, hd, hq⟩
    let a := g.symm d
    have ha : a ∈ C.supp := SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
    refine ⟨a, ha, ?_⟩
    have he : planarHistory_shift_defectEquiv v h a = d := g.apply_symm_apply d
    rw [← he, planarHistory_shift_assignedFootprint] at hq
    exact hq
  · rintro ⟨d, hd, hq⟩
    refine ⟨g d, ?_, ?_⟩
    · exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd
    · change q ∈ (h.shift v).assignedFootprint (planarHistory_shift_defectEquiv v h d)
      rw [planarHistory_shift_assignedFootprint]
      exact hq

/-- A physical diagonal shift leaves the exact planar lozenge unchanged. -/
theorem planarHistory_faceTile_diagonalShift (K : ℤ) (q : OrientedReferenceFace) :
    SosFinitePlanarHistory.faceTile (sosLocalityFaceShift (K, K, K) q) =
      SosFinitePlanarHistory.faceTile q := by
  change plaquetteEdge (q.1.1 + (K, K, K)) q.1.2 = plaquetteEdge q.1.1 q.1.2
  rw [plaquetteEdge_translate]
  simp [diagProj, translateHex, ← Prod.zero_eq_mk]

/-- The exact planar tile image of a full face carrier is insensitive to
the common diagonal lift choice. -/
theorem planarHistory_faceTile_image_diagonalPreimage (K : ℤ) (A : Set OrientedReferenceFace) :
    SosFinitePlanarHistory.faceTile '' (sosLocalityFaceShift (K, K, K) ⁻¹' A) =
      SosFinitePlanarHistory.faceTile '' A := by
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨sosLocalityFaceShift (K, K, K) q, hq, planarHistory_faceTile_diagonalShift K q⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(sosLocalityFaceShift (K, K, K)).symm q, ?_, ?_⟩
    · simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hq
    · have he := planarHistory_faceTile_diagonalShift K ((sosLocalityFaceShift (K, K, K)).symm q)
      simpa only [Equiv.apply_symm_apply] using he.symm

/-- The literal intrinsic component tile sets agree under diagonal translation. -/
theorem planarHistory_shift_componentTiles (K : ℤ) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    (h.shift (K, K, K)).componentTiles
      ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) = h.componentTiles C := by
  apply Finset.coe_injective
  simp only [SosFinitePlanarHistory.componentTiles, Finset.coe_image, Set.Finite.coe_toFinset]
  rw [planarHistory_shift_componentFootprint, planarHistory_faceTile_image_diagonalPreimage]

/-- Every intrinsic isolated energy is unchanged by physical translation. -/
theorem planarHistory_shift_defectExcess (v : Cube) (h : SosFinitePlanarHistory φ)
    (d : h.Defect) :
    (h.shift v).defectExcess (planarHistory_shift_defectEquiv v h d) = h.defectExcess d := by
  cases d with
  | inl a => exact congrArg (fun z : ℤ => (z : ℝ)) (planarHistory_shift_energy v a.1.1.1 φ.spin)
  | inr a => exact congrArg (fun z : ℤ => (z : ℝ)) (planarHistory_shift_energy v a.1.1.1 h.intermediate.1)

/-- The complete allocation to a matched component is unchanged. -/
theorem planarHistory_shift_componentExcess (v : Cube) (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) :
    (h.shift v).componentExcess ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
      h.componentExcess C := by
  let g := planarHistory_shift_graphIso v h
  unfold SosFinitePlanarHistory.componentExcess
  rw [← g.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  change (if g d ∈ (g.connectedComponentEquiv C).supp then (h.shift v).defectExcess (g d) else 0) = _
  have hm : g d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  simp only [hm]
  split_ifs
  · exact planarHistory_shift_defectExcess v h d
  · rfl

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

### `planarHistory_shift_defectEquiv`

```lean
def planarHistory_shift_defectEquiv (v: Cube) (h: SosFinitePlanarHistory φ):
 h.Defect ≃ (h.shift v).Defect
```

### `planarHistory_shift_assignedFootprint`

```lean
theorem planarHistory_shift_assignedFootprint (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect):
 (h.shift v).assignedFootprint (planarHistory_shift_defectEquiv v h d) =
 sosLocalityFaceShift v ⁻¹' h.assignedFootprint d
```

### `planarHistory_shift_graphIso`

```lean
def planarHistory_shift_graphIso (v: Cube) (h: SosFinitePlanarHistory φ):
 h.overlapGraph ≃g (h.shift v).overlapGraph
```

### `planarHistory_shift_componentFootprint`

```lean
theorem planarHistory_shift_componentFootprint (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent):
 (h.shift v).componentFootprint ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
 sosLocalityFaceShift v ⁻¹' h.componentFootprint C
```

### `planarHistory_faceTile_diagonalShift`

```lean
theorem planarHistory_faceTile_diagonalShift (K: ℤ) (q: OrientedReferenceFace):
 SosFinitePlanarHistory.faceTile (sosLocalityFaceShift (K, K, K) q) =
 SosFinitePlanarHistory.faceTile q
```

### `planarHistory_faceTile_image_diagonalPreimage`

```lean
theorem planarHistory_faceTile_image_diagonalPreimage (K: ℤ) (A: Set OrientedReferenceFace):
 SosFinitePlanarHistory.faceTile '' (sosLocalityFaceShift (K, K, K) ⁻¹' A) =
 SosFinitePlanarHistory.faceTile '' A
```

### `planarHistory_shift_componentTiles`

```lean
theorem planarHistory_shift_componentTiles (K: ℤ) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent):
 (h.shift (K, K, K)).componentTiles
 ((planarHistory_shift_graphIso (K, K, K) h).connectedComponentEquiv C) = h.componentTiles C
```

### `planarHistory_shift_defectExcess`

```lean
theorem planarHistory_shift_defectExcess (v: Cube) (h: SosFinitePlanarHistory φ)
 (d: h.Defect):
 (h.shift v).defectExcess (planarHistory_shift_defectEquiv v h d) = h.defectExcess d
```

### `planarHistory_shift_componentExcess`

```lean
theorem planarHistory_shift_componentExcess (v: Cube) (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent):
 (h.shift v).componentExcess ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) =
 h.componentExcess C
```

-/
