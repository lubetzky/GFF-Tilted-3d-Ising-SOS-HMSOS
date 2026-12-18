-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComponentEnergy
public import TiltedIsing.Impl.Sos.SmallLocalitySliceImages

/-! # Full images of actual copied component pieces

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The component slice equivalences retain complete
physical orbit images, and these determine the actual quotient lozenges.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- On the actual original reference, equality of full oriented face
orbit images implies equality of the actual geometric quotient tiles. -/
theorem planarHistory_tileImages_of_orbitImages {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (A B : Set OrientedReferenceFace)
    (hA : A ⊆ orientedReferenceFaces φ.1) (hB : B ⊆ orientedReferenceFaces φ.1)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B) :
    sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' A = sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' B := by
  have hs (A B : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
      (hB : B ⊆ orientedReferenceFaces φ.1)
      (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B) :
      sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' A ⊆ sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' B := by
    rintro t ⟨q, hq, rfl⟩
    have hm : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B := by
      rw [← he]; exact ⟨q, hq, rfl⟩
    obtain ⟨r, hr, her⟩ := hm
    let u : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, q, hA hq, rfl⟩
    exact ⟨r, hr, (sosSmallLocality_tileMap_eq_face (hφ := hφ) u r (hB hr) her.symm).symm.trans
      (sosSmallLocality_tileMap_eq_face (hφ := hφ) u q (hA hq) rfl)⟩
  exact Set.Subset.antisymm (hs A B hA hB he) (hs B A hB hA he.symm)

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

/-- The actual outer source piece retains the complete finite planar slice image. -/
theorem planarHistory_copyHistory_outerPieceEquiv_orbits
    (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarFaceSlice 0 (fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1)) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosStackCoverOccurrenceFaces (Sum.inl
        (planarHistory_copyHistory_outerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p).1) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosPlanarPhysicalSlice 0 (fun a : SosPlanarComponentOuter φ S h C => h.outerFootprint a.1) p.1 := by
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
  let hs : ∀ a, ∀ q ∈ F a, axisPlanePoint 0 q.1.1 ∈ G₀.buffer :=
    fun a q hq => G₀.buffer_mem _ (G₀.neighborhood_mem a.1 hq.2.1) _
      (by simp [sqStarDist_eq_supDist])
  let E := planarHistory_sliceEquiv_of_footprintImages 0 F G e G₀.buffer G₀.injective hs hi
  let P := planarHistory_periodicOuterPiecePresentation k D
  have hf := planarHistory_periodicOuterPiecePresentation_faces k D (P.symm (E p))
  change sosLocalityPhysicalSlice 0 G (P (P.symm (E p))).1 = _ at hf
  rw [Equiv.apply_symm_apply] at hf
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    sosStackCoverOccurrenceFaces (Sum.inl (P.symm (E p)).1) = _
  rw [← hf]
  exact planarHistory_sliceEquiv_orbits_of_footprintImages 0 F G e G₀.buffer G₀.injective hs hi p

/-- The actual inner source piece retains the complete finite planar slice image. -/
theorem planarHistory_copyHistory_innerPieceEquiv_orbits
    (C : h.overlapGraph.ConnectedComponent)
    (p : SosPlanarFaceSlice 1 (fun a : SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1)) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosStackCoverOccurrenceFaces (Sum.inr
        (planarHistory_copyHistory_innerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p).1) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosPlanarPhysicalSlice 1 (fun a : SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1) p.1 := by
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
  let hs : ∀ a, ∀ q ∈ F a, axisPlanePoint 1 q.1.1 ∈ G₁.buffer :=
    fun a q hq => G₁.buffer_mem _ (G₁.neighborhood_mem a.1 hq.1.2.1) _
      (by simp [sqStarDist_eq_supDist])
  let E := planarHistory_sliceEquiv_of_footprintImages 1 F G e G₁.buffer G₁.injective hs hi
  let P := planarHistory_periodicInnerPiecePresentation k D
  have hf := planarHistory_periodicInnerPiecePresentation_faces k D (P.symm (E p))
  change sosLocalityPhysicalSlice 1 G (P (P.symm (E p))).1 = _ at hf
  rw [Equiv.apply_symm_apply] at hf
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    sosStackCoverOccurrenceFaces (Sum.inr (P.symm (E p)).1) = _
  rw [← hf]
  exact planarHistory_sliceEquiv_orbits_of_footprintImages 1 F G e G₁.buffer G₁.injective hs hi p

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

### `planarHistory_tileImages_of_orbitImages`

```lean
theorem planarHistory_tileImages_of_orbitImages {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (A B: Set OrientedReferenceFace)
 (hA: A ⊆ orientedReferenceFaces φ.1) (hB: B ⊆ orientedReferenceFaces φ.1)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' B):
 sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' A = sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' B
```

### `planarHistory_copyHistory_outerPieceEquiv_orbits`

```lean
theorem planarHistory_copyHistory_outerPieceEquiv_orbits
 (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarFaceSlice 0 (fun a: SosPlanarComponentOuter φ S h C => h.outerFootprint a.1)):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosStackCoverOccurrenceFaces (Sum.inl
 (planarHistory_copyHistory_outerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p).1) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosPlanarPhysicalSlice 0 (fun a: SosPlanarComponentOuter φ S h C => h.outerFootprint a.1) p.1
```

### `planarHistory_copyHistory_innerPieceEquiv_orbits`

```lean
theorem planarHistory_copyHistory_innerPieceEquiv_orbits
 (C: h.overlapGraph.ConnectedComponent)
 (p: SosPlanarFaceSlice 1 (fun a: SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1)):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosStackCoverOccurrenceFaces (Sum.inr
 (planarHistory_copyHistory_innerPieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p).1) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosPlanarPhysicalSlice 1 (fun a: SosPlanarComponentInner φ S h C => h.innerFootprint a.1 ∩ orientedReferenceFaces φ.1) p.1
```

-/
