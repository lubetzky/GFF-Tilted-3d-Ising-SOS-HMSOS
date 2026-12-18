-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicSliceRecovery

/-! # Actual copied component incidence-slice equivalences

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Restrict the actual copied outer/inner member
bijections to the matched base component, and identify all of its actual
source stack-cover pieces with its finite planar incidence slices.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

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

/-- Outer members of one finite planar component. -/
abbrev SosPlanarComponentOuter (C : h.overlapGraph.ConnectedComponent) :=
  {a : h.OuterDefect // Sum.inl a ∈ C.supp}

/-- Inner members of one finite planar component. -/
abbrev SosPlanarComponentInner (C : h.overlapGraph.ConnectedComponent) :=
  {a : h.InnerDefect // Sum.inr a ∈ C.supp}

/-- The actual copied outer member map restricts to each matched component. -/
def planarHistory_copyHistory_componentOuterMembers (C : h.overlapGraph.ConnectedComponent) :
    SosPlanarComponentOuter φ S h C ≃
      SosPeriodicComponentOuter
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) := by
  apply (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h).subtypeEquiv
  intro a
  exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
    (φ := planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj)).symm

/-- The actual copied inner member map restricts to each matched component. -/
def planarHistory_copyHistory_componentInnerMembers (C : h.overlapGraph.ConnectedComponent) :
    SosPlanarComponentInner φ S h C ≃
      SosPeriodicComponentInner
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) := by
  apply (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h).subtypeEquiv
  intro a
  exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
    (φ := planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj)).symm

/-- All outer incidence slices of a finite planar component correspond to
all actual source pieces of its copied periodic component. -/
def planarHistory_copyHistory_outerPieceEquiv (C : h.overlapGraph.ConnectedComponent) :
    SosPlanarFaceSlice 0 (fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1) ≃
      SosStackCoverActualOuterPieceIndex
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let F := fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1
  let G := fun a : SosPeriodicComponentOuter k D => historyOuterFootprint k a.1
  let e := planarHistory_copyHistory_componentOuterMembers φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C
  have hi (a) : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a :=
    planarHistory_copyHistory_outerFootprint_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h a.1
      G₀.testWindow G₀.buffer G₀.copy_mem (G₀.support_mem a.1)
      (G₀.neighborhood_mem a.1) (G₀.edge_mem a.1) G₀.buffer_mem G₀.injective
  exact (planarHistory_sliceEquiv_of_footprintImages 0 F G e G₀.buffer G₀.injective
    (fun a q hq => G₀.buffer_mem _ (G₀.neighborhood_mem a.1 hq.2.1) _
      (by simp [sqStarDist_eq_supDist])) hi).trans
    (planarHistory_periodicOuterPiecePresentation k D).symm

/-- All common-reference inner slices correspond to the actual inner
source pieces, using the inner sorting quotient and normal permutation. -/
def planarHistory_copyHistory_innerPieceEquiv (C : h.overlapGraph.ConnectedComponent) :
    SosPlanarFaceSlice 1 (fun a : SosPlanarComponentInner φ S h C =>
      h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1) ≃
      SosStackCoverActualInnerPieceIndex
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let F := fun a : SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1
  let G := fun a : SosPeriodicComponentInner k D => historyInnerFootprint k a.1 ∩ orientedReferenceFaces φ.1
  let e := planarHistory_copyHistory_componentInnerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C
  have hi (a) : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a :=
    planarHistory_copyHistory_innerCommonFootprint_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h a.1
      G₁.testWindow G₁.buffer G₁.copy_mem (G₁.support_mem a.1)
      (G₁.neighborhood_mem a.1) (G₁.edge_mem a.1) G₁.buffer_mem G₁.injective
  exact (planarHistory_sliceEquiv_of_footprintImages 1 F G e G₁.buffer G₁.injective
    (fun a q hq => G₁.buffer_mem _ (G₁.neighborhood_mem a.1 hq.1.2.1) _
      (by simp [sqStarDist_eq_supDist])) hi).trans
    (planarHistory_periodicInnerPiecePresentation k D).symm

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

### `planarHistory_copyHistory_componentOuterMembers`

```lean
def planarHistory_copyHistory_componentOuterMembers (C: h.overlapGraph.ConnectedComponent):
 SosPlanarComponentOuter φ S h C ≃
 SosPeriodicComponentOuter
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
```

### `planarHistory_copyHistory_componentInnerMembers`

```lean
def planarHistory_copyHistory_componentInnerMembers (C: h.overlapGraph.ConnectedComponent):
 SosPlanarComponentInner φ S h C ≃
 SosPeriodicComponentInner
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
```

### `planarHistory_copyHistory_outerPieceEquiv`

```lean
def planarHistory_copyHistory_outerPieceEquiv (C: h.overlapGraph.ConnectedComponent):
 SosPlanarFaceSlice 0 (fun a: SosPlanarComponentOuter φ S h C => h.outerFootprint a.1) ≃
 SosStackCoverActualOuterPieceIndex
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
```

### `planarHistory_copyHistory_innerPieceEquiv`

```lean
def planarHistory_copyHistory_innerPieceEquiv (C: h.overlapGraph.ConnectedComponent):
 SosPlanarFaceSlice 1 (fun a: SosPlanarComponentInner φ S h C =>
 h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1) ≃
 SosStackCoverActualInnerPieceIndex
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosPlanarComponentOuter`

```lean
abbrev SosPlanarComponentOuter (C : h.overlapGraph.ConnectedComponent)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `SosPlanarComponentInner`

```lean
abbrev SosPlanarComponentInner (C : h.overlapGraph.ConnectedComponent)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
