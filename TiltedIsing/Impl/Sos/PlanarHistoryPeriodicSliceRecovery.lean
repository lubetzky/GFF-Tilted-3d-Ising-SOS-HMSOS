-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPiecePresentation

/-! # Recovering actual slice tests from complete footprint images

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The physical face-orbit image and embedded
transverse slots determine every nonempty incidence slice. Thus slice
identities are consequences of footprint copying, not extra test premises.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {α β : Type*}

/-- Complete footprint images and an embedded slot carrier determine each
actual periodic normal-and-slot slice image. -/
theorem planarHistory_sliceImages_of_footprintImages
    (i : Fin 3) (F : α → Set OrientedReferenceFace) (G : β → Set OrientedReferenceFace)
    (e : α ≃ β) (U : Set Square)
    (hU : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
    (hslot : ∀ a, ∀ q ∈ F a, axisPlanePoint i q.1.1 ∈ U)
    (himages : ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a)
    (a : α) (v : Square) (hv : v ∈ U) (j : Fin 3) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosLocalityPhysicalSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i G (e a, QuotientAddGroup.mk v, j) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosPlanarPhysicalSlice i F (a, v, j) := by
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hm : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a := by
      rw [← himages a]
      exact ⟨q, hq.1, rfl⟩
    obtain ⟨r, hr, her⟩ := hm
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ i r q her
    exact ⟨r, ⟨hr, hl.1.trans hq.2.1, hU (hslot a r hr) hv (hl.2.1.trans hq.2.2)⟩, her⟩
  · rintro ⟨r, hr, rfl⟩
    have hm : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) := by
      rw [himages a]
      exact ⟨r, hr.1, rfl⟩
    obtain ⟨q, hq, heq⟩ := hm
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ i q r heq
    exact ⟨q, ⟨hq, hl.1.trans hr.2.1, hl.2.1.trans (congrArg QuotientAddGroup.mk hr.2.2)⟩, heq⟩

/-- All nonempty incidence slices correspond once the complete footprint
image and the slot embedding have been established. -/
def planarHistory_sliceEquiv_of_footprintImages
    (i : Fin 3) (F : α → Set OrientedReferenceFace) (G : β → Set OrientedReferenceFace)
    (e : α ≃ β) (U : Set Square)
    (hU : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
    (hslot : ∀ a, ∀ q ∈ F a, axisPlanePoint i q.1.1 ∈ U)
    (himages : ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a) :
    SosPlanarFaceSlice i F ≃ SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i G :=
  planarHistory_sliceEquiv_of_footprintAndSliceImages i F G e U hU
    (fun _ ⟨q, hq⟩ => hq.2.2 ▸ hslot _ q hq.1) himages
    (planarHistory_sliceImages_of_footprintImages i F G e U hU hslot himages)

/-- The derived incidence equivalence preserves the complete row image. -/
theorem planarHistory_sliceEquiv_orbits_of_footprintImages
    (i : Fin 3) (F : α → Set OrientedReferenceFace) (G : β → Set OrientedReferenceFace)
    (e : α ≃ β) (U : Set Square)
    (hU : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
    (hslot : ∀ a, ∀ q ∈ F a, axisPlanePoint i q.1.1 ∈ U)
    (himages : ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a)
    (p : SosPlanarFaceSlice i F) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosLocalityPhysicalSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i G
        (planarHistory_sliceEquiv_of_footprintImages i F G e U hU hslot himages p).1 =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' sosPlanarPhysicalSlice i F p.1 :=
  planarHistory_sliceEquiv_orbits_of_footprintAndSliceImages i F G e U hU
    (fun _ ⟨q, hq⟩ => hq.2.2 ▸ hslot _ q hq.1) himages
    (planarHistory_sliceImages_of_footprintImages i F G e U hU hslot himages) p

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

### `planarHistory_sliceImages_of_footprintImages`

```lean
theorem planarHistory_sliceImages_of_footprintImages
 (i: Fin 3) (F: α → Set OrientedReferenceFace) (G: β → Set OrientedReferenceFace)
 (e: α ≃ β) (U: Set Square)
 (hU: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
 (hslot: ∀ a, ∀ q ∈ F a, axisPlanePoint i q.1.1 ∈ U)
 (himages: ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a)
 (a: α) (v: Square) (hv: v ∈ U) (j: Fin 3):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosLocalityPhysicalSlice (n
```

### `planarHistory_sliceEquiv_of_footprintImages`

```lean
def planarHistory_sliceEquiv_of_footprintImages
 (i: Fin 3) (F: α → Set OrientedReferenceFace) (G: β → Set OrientedReferenceFace)
 (e: α ≃ β) (U: Set Square)
 (hU: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
 (hslot: ∀ a, ∀ q ∈ F a, axisPlanePoint i q.1.1 ∈ U)
 (himages: ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a):
 SosPlanarFaceSlice i F ≃ SosLocalityFaceSlice (n
```

### `planarHistory_sliceEquiv_orbits_of_footprintImages`

```lean
theorem planarHistory_sliceEquiv_orbits_of_footprintImages
 (i: Fin 3) (F: α → Set OrientedReferenceFace) (G: β → Set OrientedReferenceFace)
 (e: α ≃ β) (U: Set Square)
 (hU: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
 (hslot: ∀ a, ∀ q ∈ F a, axisPlanePoint i q.1.1 ∈ U)
 (himages: ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a)
 (p: SosPlanarFaceSlice i F):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosLocalityPhysicalSlice (n
```

-/
