-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicTubeImage

/-! # Actual quotient tile tests of copied planar components

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Complete oriented face-orbit transport identifies
the actual source piece tile sets and base component tile sets.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicComponentTilesTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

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

/-- The actual outer source piece has exactly the projected finite
planar slice tiles, with the original owner and normal retained. -/
theorem planarHistory_copyHistory_outerPieceEquiv_tiles
    (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarFaceSlice 0 (fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1)) :
    projectedPieceTiles n Θ₁ Θ₂
      (sosStackCoverComponentPeriodicPieces
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
        (Sum.inl (planarHistory_copyHistory_outerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))) =
    (h.sliceTiles hS (Sum.inl p.1.1.1) (p.1.2.1, p.1.2.2)).image
      (projectPeriodicTile n Θ₁ Θ₂) := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let a := planarHistory_copyHistory_outerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  have he := planarHistory_tileImages_of_orbitImages φ hφ
    (sosStackCoverOccurrenceFaces (Sum.inl a.1))
    (sosPlanarPhysicalSlice 0 (fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1) p.1)
    (fun q hq => hq.1.1)
    (fun q hq => hq.1.1)
    (planarHistory_copyHistory_outerPieceEquiv_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p)
  apply Finset.coe_injective
  change (↑(projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow k D (Sum.inl a))) : Set (PeriodicTile n Θ₁ Θ₂)) = _
  rw [← sosStackCoverActualPieceRow_occurrence_eq,
    sosSmallLocality_occurrenceImage_eq_faces]
  change sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' sosStackCoverOccurrenceFaces (Sum.inl a.1) = _
  rw [he]
  simp only [SosLocalPlanarHistory.sliceTiles, Finset.coe_image, Set.Finite.coe_toFinset,
    Set.image_image]
  rfl

/-- The actual inner source piece has exactly the projected finite
planar slice tiles, with the original owner and normal retained. -/
theorem planarHistory_copyHistory_innerPieceEquiv_tiles
    (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarFaceSlice 1 (fun a : SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1)) :
    projectedPieceTiles n Θ₁ Θ₂
      (sosStackCoverComponentPeriodicPieces
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
        (Sum.inr (planarHistory_copyHistory_innerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))) =
    (h.sliceTiles hS (Sum.inr p.1.1.1) (p.1.2.1, p.1.2.2)).image
      (projectPeriodicTile n Θ₁ Θ₂) := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let a := planarHistory_copyHistory_innerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  have he := planarHistory_tileImages_of_orbitImages φ hφ
    (sosStackCoverOccurrenceFaces (Sum.inr a.1))
    (sosPlanarPhysicalSlice 1 (fun a : SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1) p.1)
    (fun q hq => hq.1.2)
    (fun q hq => hq.1.2)
    (planarHistory_copyHistory_innerPieceEquiv_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p)
  apply Finset.coe_injective
  change (↑(projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow k D (Sum.inr a))) : Set (PeriodicTile n Θ₁ Θ₂)) = _
  rw [← sosStackCoverActualPieceRow_occurrence_eq,
    sosSmallLocality_occurrenceImage_eq_faces]
  change sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' sosStackCoverOccurrenceFaces (Sum.inr a.1) = _
  rw [he]
  simp only [SosLocalPlanarHistory.sliceTiles, Finset.coe_image, Set.Finite.coe_toFinset,
    Set.image_image]
  rfl

/-- The actual copied source component pattern is exactly the geometric
projection of its full planar component footprint. -/
theorem planarHistory_copyHistory_componentTiles
    (C : h.overlapGraph.ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) =
    (h.componentTiles hS C).image (projectPeriodicTile n Θ₁ Θ₂) := by
  apply Finset.coe_injective
  rw [sosSmallLocality_componentTiles_eq_faces]
  rw [planarHistory_tileImages_of_orbitImages φ hφ _ _
    (historyFootprint_subset _ _)
    (fun q hq => h.footprint_subset ((Set.ext_iff.mp h.footprint_eq_components q).mpr
      (Set.mem_iUnion.mpr ⟨C, hq⟩)))
    (planarHistory_copyHistory_component_orbits_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C)]
  simp only [SosLocalPlanarHistory.componentTiles, Finset.coe_image, Set.Finite.coe_toFinset,
    Set.image_image]
  rfl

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

### `planarHistory_copyHistory_outerPieceEquiv_tiles`

```lean
theorem planarHistory_copyHistory_outerPieceEquiv_tiles
 (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarFaceSlice 0 (fun a: SosPlanarComponentOuter φ S h C => h.outerFootprint a.1)):
 projectedPieceTiles n Θ₁ Θ₂
 (sosStackCoverComponentPeriodicPieces
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
 (Sum.inl (planarHistory_copyHistory_outerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))) =
 (h.sliceTiles hS (Sum.inl p.1.1.1) (p.1.2.1, p.1.2.2)).image
 (projectPeriodicTile n Θ₁ Θ₂)
```

### `planarHistory_copyHistory_innerPieceEquiv_tiles`

```lean
theorem planarHistory_copyHistory_innerPieceEquiv_tiles
 (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarFaceSlice 1 (fun a: SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1)):
 projectedPieceTiles n Θ₁ Θ₂
 (sosStackCoverComponentPeriodicPieces
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
 (Sum.inr (planarHistory_copyHistory_innerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p))) =
 (h.sliceTiles hS (Sum.inr p.1.1.1) (p.1.2.1, p.1.2.2)).image
 (projectPeriodicTile n Θ₁ Θ₂)
```

### `planarHistory_copyHistory_componentTiles`

```lean
theorem planarHistory_copyHistory_componentTiles
 (C: h.overlapGraph.ConnectedComponent):
 sosStackCoverComponentPeriodicTiles
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) =
 (h.componentTiles hS C).image (projectPeriodicTile n Θ₁ Θ₂)
```

-/
