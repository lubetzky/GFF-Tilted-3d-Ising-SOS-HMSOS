-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComponentTests

/-! # All component incidences and their actual retained-row tests

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every nonempty planar incidence
retains its owner, slot and normal, and corresponds to exactly one actual
source piece. Its retained-row test is the literal planar slice-size test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicRetainedTestsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

section Planar
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (h : SosLocalPlanarHistory φ S)

/-- The complete nonempty outer and common inner incidences of a component. -/
abbrev SosPlanarComponentSlice (C : h.overlapGraph.ConnectedComponent) :=
  SosPlanarFaceSlice 0 (fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1) ⊕
  SosPlanarFaceSlice 1 (fun a : SosPlanarComponentInner φ S h C =>
    h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1)

/-- The actual owner of a component incidence. -/
def planarHistory_componentSliceDefect {C : h.overlapGraph.ConnectedComponent} :
    SosPlanarComponentSlice h C → h.Defect :=
  Sum.elim (fun p => Sum.inl p.1.1.1) (fun p => Sum.inr p.1.1.1)

/-- The actual unquotiented slot and normal of a component incidence. -/
def planarHistory_componentSliceSlot {C : h.overlapGraph.ConnectedComponent} :
    SosPlanarComponentSlice h C → Square × Fin 3 :=
  Sum.elim (fun p => p.1.2) (fun p => p.1.2)

/-- Every labelled incidence belongs to its component. -/
theorem planarHistory_componentSlice_mem {C : h.overlapGraph.ConnectedComponent}
    (p : SosPlanarComponentSlice h C) : planarHistory_componentSliceDefect h p ∈ C.supp := by
  cases p with
  | inl p => exact p.1.1.2
  | inr p => exact p.1.1.2

/-- A complete component slice is part of the actual component footprint. -/
theorem planarHistory_componentSlice_subset {C : h.overlapGraph.ConnectedComponent}
    (p : SosPlanarComponentSlice h C) :
    h.sliceFaces (planarHistory_componentSliceDefect h p)
      (planarHistory_componentSliceSlot h p).1 (planarHistory_componentSliceSlot h p).2 ⊆
      h.componentFootprint C := by
  intro q hq
  rw [h.componentFootprint_eq_slices]
  exact Set.mem_iUnion₂.mpr ⟨_, planarHistory_componentSlice_mem h p,
    Set.mem_iUnion₂.mpr ⟨_, _, hq⟩⟩

/-- The finite lozenge set of a complete actual planar incidence. -/
def planarHistory_componentSliceTiles (hS : S.Finite) {C : h.overlapGraph.ConnectedComponent}
    (p : SosPlanarComponentSlice h C) : Finset (HexVertex × HexVertex) :=
  h.sliceTiles hS (planarHistory_componentSliceDefect h p) (planarHistory_componentSliceSlot h p)

/-- Every slice lozenge is in its actual component, including repeated incidences. -/
theorem planarHistory_componentSliceTiles_subset (hS : S.Finite)
    {C : h.overlapGraph.ConnectedComponent} (p : SosPlanarComponentSlice h C) :
    planarHistory_componentSliceTiles h hS p ⊆ h.componentTiles hS C := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨q, (h.componentFootprint_finite hS C).mem_toFinset.mpr
    (planarHistory_componentSlice_subset h p (((h.sliceFaces_finite hS _ _ _).mem_toFinset.mp hq))), rfl⟩
end Planar

variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' S,
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))
    (h : SosLocalPlanarHistory φ S)
    (G₀ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 S h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1))
    (G₁ : PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 S h.InnerDefect
      (fun g => axisDefectSupport 1 g.1.1.1 h.intermediate.1))
    (hfaces : ∀ g, ∀ q ∈ h.innerFootprint g,
      q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)

    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)

/-- The actual whole source piece carrier, with both stage labels retained. -/
def planarHistory_copyHistory_pieceEquiv (C : h.overlapGraph.ConnectedComponent) :
    SosPlanarComponentSlice h C ≃
      SosStackCoverActualPieceIndex (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) :=
  Equiv.sumCongr (planarHistory_copyHistory_outerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C)
    (planarHistory_copyHistory_innerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C)

/-- The actual quotient piece consists of exactly the projected planar incidence tiles. -/
theorem planarHistory_copyHistory_pieceEquiv_tiles (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarComponentSlice h C) :
    projectedPieceTiles n Θ₁ Θ₂
      (sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
        (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p)) =
    (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) := by
  cases p with
  | inl p => exact planarHistory_copyHistory_outerPieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  | inr p => exact planarHistory_copyHistory_innerPieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p

/-- Every actual source piece retains the number of planar slice lozenges. -/
theorem planarHistory_copyHistory_pieceEquiv_card (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarComponentSlice h C) :
    (projectedPieceTiles n Θ₁ Θ₂
      (sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
        (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))).card =
    (planarHistory_componentSliceTiles h hS p).card := by
  rw [planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p]
  apply Finset.card_image_iff.mpr
  exact (planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C).mono
    (planarHistory_componentSliceTiles_subset h hS p)

/-- The actual retained-row test is exactly the planar slice-size test
at the source long-row scale. -/
theorem planarHistory_copyHistory_retainedPiece_iff (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (hL : 1 < L) (p : SosPlanarComponentSlice h C) :
    planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p ∈
      retainedRows (sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)) L ↔
      L ≤ ((planarHistory_componentSliceTiles h hS p).card : ℝ) := by
  rw [sosSmallLocality_retained_iff_projectedCard _ L hL
    (sosStackCover _ _).rowsProjectInjectively,
    planarHistory_copyHistory_pieceEquiv_card φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p]

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual carrier and test transport

These are construction lemmas for §3.2.3 [`sec:sos-positive-expansion`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]; §3.2.5 [`sec:sos-mixed-coefficients`]. They are not declarations of the complete
 source node. Statements below are verbatim in their enclosing
namespace and section-variable context.

* Reference quantifiers: `n Θ₁ Θ₂`, `φ`, `hφ` retain the actual period
 lattice and monotone original reference.
* History quantifiers: `h` is the complete unordered planar two-stage
 history; `C` is its actual base overlap component. Outer and inner
 indices retain their actual owner, slot, face normal and stage reference.
* Construction geometry: finite modification windows, adjacent-cube
 embedding, transverse support buffers and footprint injectivity are
 explicit helper inputs. They must be derived from source smallness
 before use in the node; no source node receives these as extra premises.
* Energy clause: isolated energies use the full physical bond sum and
 the actual intermediate inner reference, as required.
* Face and slice clauses: image equalities use complete oriented face
 orbits and actual quotient lozenges. Nonempty incidence carriers discard
 precisely the empty slices; they retain repeated owner incidences.
* Branch clauses: `β` and `L` are the displayed scale parameters; where
 required, `hL` is exactly the source long-row regime `1 < L`.
* Tube clause: closure is the actual positive-area tiling closure of
 the union of open balls around the full center tile carrier.
* Every equivalence or equality below states its complete conclusion in
 the displayed codomain or equation. Auxiliary image/embedding hypotheses
 are construction dependencies, not unproved source-result assumptions.

### `planarHistory_componentSliceDefect`

```lean
def planarHistory_componentSliceDefect {C: h.overlapGraph.ConnectedComponent} :
 SosPlanarComponentSlice h C → h.Defect
```

### `planarHistory_componentSliceSlot`

```lean
def planarHistory_componentSliceSlot {C: h.overlapGraph.ConnectedComponent} :
 SosPlanarComponentSlice h C → Square × Fin 3
```

### `planarHistory_componentSlice_mem`

```lean
theorem planarHistory_componentSlice_mem {C: h.overlapGraph.ConnectedComponent}
 (p: SosPlanarComponentSlice h C): planarHistory_componentSliceDefect h p ∈ C.supp
```

### `planarHistory_componentSlice_subset`

```lean
theorem planarHistory_componentSlice_subset {C: h.overlapGraph.ConnectedComponent}
 (p: SosPlanarComponentSlice h C):
 h.sliceFaces (planarHistory_componentSliceDefect h p)
 (planarHistory_componentSliceSlot h p).1 (planarHistory_componentSliceSlot h p).2 ⊆
 h.componentFootprint C
```

### `planarHistory_componentSliceTiles`

```lean
def planarHistory_componentSliceTiles (hS: S.Finite) {C: h.overlapGraph.ConnectedComponent}
 (p: SosPlanarComponentSlice h C): Finset (HexVertex × HexVertex)
```

### `planarHistory_componentSliceTiles_subset`

```lean
theorem planarHistory_componentSliceTiles_subset (hS: S.Finite)
 {C: h.overlapGraph.ConnectedComponent} (p: SosPlanarComponentSlice h C):
 planarHistory_componentSliceTiles h hS p ⊆ h.componentTiles hS C
```

### `planarHistory_copyHistory_pieceEquiv`

```lean
def planarHistory_copyHistory_pieceEquiv (C: h.overlapGraph.ConnectedComponent):
 SosPlanarComponentSlice h C ≃
 SosStackCoverActualPieceIndex (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
```

### `planarHistory_copyHistory_pieceEquiv_tiles`

```lean
theorem planarHistory_copyHistory_pieceEquiv_tiles (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarComponentSlice h C):
 projectedPieceTiles n Θ₁ Θ₂
 (sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
 (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p)) =
 (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂)
```

### `planarHistory_copyHistory_pieceEquiv_card`

```lean
theorem planarHistory_copyHistory_pieceEquiv_card (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarComponentSlice h C):
 (projectedPieceTiles n Θ₁ Θ₂
 (sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
 (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))).card =
 (planarHistory_componentSliceTiles h hS p).card
```

### `planarHistory_copyHistory_retainedPiece_iff`

```lean
theorem planarHistory_copyHistory_retainedPiece_iff (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (hL: 1 < L) (p: SosPlanarComponentSlice h C):
 planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p ∈
 retainedRows (sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)) L ↔
 L ≤ ((planarHistory_componentSliceTiles h hS p).card: ℝ)
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosPlanarComponentSlice`

```lean
abbrev SosPlanarComponentSlice (C : h.overlapGraph.ConnectedComponent)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
