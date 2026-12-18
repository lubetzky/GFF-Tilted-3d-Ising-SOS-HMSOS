-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicRetainedTests

/-! # Actual source retained tubes and finite planar slices

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The source's chosen periodic row presentation
has the same projected tube as the literal finite planar slice. This
uses complete center tile images and preserves the positive-area closure.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicPieceTubesTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A complete physical oriented face of a monotone reference projects
to its actual tiling lozenge. -/
theorem planarHistory_faceTile_mem_tiling {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1) :
    SosLocalPlanarHistory.faceTile q ∈ surfacePlaquetteImage φ.1 :=
  ⟨⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩, rfl⟩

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

include hφ in
/-- All actual planar component lozenges lie in the original tiling. -/
theorem planarHistory_componentTiles_subset_tiling (C : h.overlapGraph.ConnectedComponent) :
    (h.componentTiles hS C : Set _) ⊆ surfacePlaquetteImage φ.1 := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  apply planarHistory_faceTile_mem_tiling φ hφ q
  apply h.footprint_subset
  rw [h.footprint_eq_components]
  exact Set.mem_iUnion.mpr ⟨C, (h.componentFootprint_finite hS C).mem_toFinset.mp hq⟩

include hφ in
/-- The complete finite center carrier of every incidence is in the original tiling. -/
theorem planarHistory_componentSliceTiles_subset_tiling
    {C : h.overlapGraph.ConnectedComponent} (p : SosPlanarComponentSlice h C) :
    (planarHistory_componentSliceTiles h hS p : Set _) ⊆ surfacePlaquetteImage φ.1 :=
  fun _ ht => planarHistory_componentTiles_subset_tiling φ hφ S hS h C
    (planarHistory_componentSliceTiles_subset h hS p ht)

/-- The actual source row tube is the projected literal planar slice tube,
regardless of the source's choice of the row's period representative. -/
theorem planarHistory_copyHistory_pieceTube (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarComponentSlice h C) (J : StraightRow)
    (hp : sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
      (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = Sum.inr J) (R : ℝ) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) J R =
      projectPeriodicTile n Θ₁ Θ₂ '' h.sliceTube hS
        (planarHistory_componentSliceDefect h p) (planarHistory_componentSliceSlot h p) R := by
  have he := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  rw [hp] at he
  change J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) =
    (planarHistory_componentSliceTiles h hS p).image (projectPeriodicTile n Θ₁ Θ₂) at he
  exact planarHistory_projectedTube_eq_of_centerTileImage_eq (physicalFootprintReference φ hφ)
    J.tiles (planarHistory_componentSliceTiles h hS p) R
    ((sosStackCover _ _).rowsInReference _ J hp)
    (planarHistory_componentSliceTiles_subset_tiling φ hφ S hS h p) he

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

### `planarHistory_faceTile_mem_tiling`

```lean
theorem planarHistory_faceTile_mem_tiling {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (q: OrientedReferenceFace) (hq: q ∈ orientedReferenceFaces φ.1):
 SosLocalPlanarHistory.faceTile q ∈ surfacePlaquetteImage φ.1
```

### `planarHistory_componentTiles_subset_tiling`

```lean
theorem planarHistory_componentTiles_subset_tiling (C: h.overlapGraph.ConnectedComponent):
 (h.componentTiles hS C: Set _) ⊆ surfacePlaquetteImage φ.1
```

### `planarHistory_componentSliceTiles_subset_tiling`

```lean
theorem planarHistory_componentSliceTiles_subset_tiling
 {C: h.overlapGraph.ConnectedComponent} (p: SosPlanarComponentSlice h C):
 (planarHistory_componentSliceTiles h hS p: Set _) ⊆ surfacePlaquetteImage φ.1
```

### `planarHistory_copyHistory_pieceTube`

```lean
theorem planarHistory_copyHistory_pieceTube (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarComponentSlice h C) (J: StraightRow)
 (hp: sosStackCoverComponentPeriodicPieces (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
 (planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p) = Sum.inr J) (R: ℝ):
 projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) J R =
 projectPeriodicTile n Θ₁ Θ₂ '' h.sliceTube hS
 (planarHistory_componentSliceDefect h p) (planarHistory_componentSliceSlot h p) R
```

-/
