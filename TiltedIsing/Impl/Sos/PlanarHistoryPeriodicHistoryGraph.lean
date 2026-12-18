-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarriedImage

/-! # Actual copied history component bijections

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A fixed embedded support neighborhood supplies
the actual footprint identities and hence the source component bijection.
The geometry record below is proof data, never a coefficient counting index.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Explicit transverse embedding data for an actual family of supports.
The inner test window includes both endpoints of every footprint wall;
the larger buffer excludes interference from another period copy. -/
structure PlanarHistoryFootprintEmbedding (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (S : Set Cube) (ι : Type*) (support : ι → Set Square) where
  testWindow : Set Square
  buffer : Set Square
  copy_mem : S ⊆ axisPlanePoint i ⁻¹' buffer
  support_mem : ∀ d, support d ⊆ buffer
  neighborhood_mem : ∀ d, nbhd2 (support d) ⊆ testWindow
  edge_mem : ∀ d, ∀ x ∈ nbhd2 (support d), ∀ y, x = y ∨ SqStarAdj x y → y ∈ testWindow
  buffer_mem : ∀ x ∈ testWindow, ∀ y, sqStarDist x y ≤ 2 → y ∈ buffer
  injective : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) buffer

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

include G₀ G₁ hfaces in
/-- Every assigned footprint of the actual copied source history has
exactly the full orbit image of its planar assigned footprint, including
all creating-owner contributions to inner footprints. -/
theorem planarHistory_copyHistory_assignedFootprint_orbits_of_embedding (d : h.Defect) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyAssignedFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_defectEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h d) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint d := by
  have hO (a : h.OuterDefect) := planarHistory_copyHistory_outerFootprint_orbits
    φ hφ S T hS hST hT hnb V hSV hstar hV h a G₀.testWindow G₀.buffer G₀.copy_mem
    (G₀.support_mem a) (G₀.neighborhood_mem a) (G₀.edge_mem a) G₀.buffer_mem G₀.injective
  have hI (g : h.InnerDefect) := planarHistory_copyHistory_innerFootprint_orbits
    φ hφ S T hS hST hT hnb V hSV hstar hV h g G₁.testWindow G₁.buffer G₁.copy_mem
    (G₁.support_mem g) (G₁.neighborhood_mem g) (G₁.edge_mem g) G₁.buffer_mem G₁.injective
  cases d with
  | inl a => exact hO a
  | inr g =>
    exact planarHistory_carriedFootprint_orbits_of_copyData h
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 T hST hT
      (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h)
      (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h)
      (planarHistory_copyHistory_outer_configuration φ hφ S T hS hST hT hnb V hSV hstar hV h)
      hO hI hfaces g

/-- The actual copied source history has exactly the planar base component
decomposition, once the fixed geometric embedding has been proved. -/
def planarHistory_copyHistory_graphIso_of_embedding
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint) :
    h.overlapGraph ≃g historyOverlapGraph
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 :=
  planarHistory_periodicGraphIso_of_footprintImages h
    (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    (planarHistory_copyHistory_defectEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h)
    (planarHistory_copyHistory_assignedFootprint_orbits_of_embedding
      φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces) hinj

/-- The actual source component bijection preserves every full physical
component orbit image, retaining the complete decorated base component. -/
theorem planarHistory_copyHistory_component_orbits_of_embedding
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)
    (C : h.overlapGraph.ConnectedComponent) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' Interface.historyFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding
        φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.componentFootprint C :=
  planarHistory_periodicComponent_orbits_of_footprintImages h
    (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    (planarHistory_copyHistory_defectEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h)
    (planarHistory_copyHistory_assignedFootprint_orbits_of_embedding
      φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces) hinj C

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

### `planarHistory_copyHistory_assignedFootprint_orbits_of_embedding`

```lean
theorem planarHistory_copyHistory_assignedFootprint_orbits_of_embedding (d: h.Defect):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyAssignedFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_defectEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h d) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint d
```

### `planarHistory_copyHistory_graphIso_of_embedding`

```lean
def planarHistory_copyHistory_graphIso_of_embedding
 (hinj: Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint):
 h.overlapGraph ≃g historyOverlapGraph
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
```

### `planarHistory_copyHistory_component_orbits_of_embedding`

```lean
theorem planarHistory_copyHistory_component_orbits_of_embedding
 (hinj: Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)
 (C: h.overlapGraph.ConnectedComponent):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' Interface.historyFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding
 φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.componentFootprint C
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `PlanarHistoryFootprintEmbedding`

```lean
structure PlanarHistoryFootprintEmbedding (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (S : Set Cube) (ι : Type*) (support : ι → Set Square)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
