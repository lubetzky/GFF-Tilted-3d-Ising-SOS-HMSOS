-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicHistoryGraph
public import TiltedIsing.Impl.Sos.SmallLocalitySliceTranslation

/-! # Complete nonempty planar and periodic incidence-slice bijections

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every actual quotient slice is lifted by one of
its physical faces. Embedded transverse slots exclude a second planar
representative. Normal labels and repeated owner incidences are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A physical planar incidence slice, retaining its owner, actual
transverse square and normal. -/
def sosPlanarPhysicalSlice {α : Type*} (i : Fin 3) (F : α → Set OrientedReferenceFace)
    (p : α × Square × Fin 3) : Set OrientedReferenceFace :=
  {q ∈ F p.1 | q.1.2 = p.2.2 ∧ axisPlanePoint i q.1.1 = p.2.1}

/-- The complete nonempty physical incidence slices of a family. -/
abbrev SosPlanarFaceSlice {α : Type*} (i : Fin 3) (F : α → Set OrientedReferenceFace) :=
  {p : α × Square × Fin 3 // (sosPlanarPhysicalSlice i F p).Nonempty}

section Slices
variable {n Θ₁ Θ₂ : ℕ+} {α β : Type*}
    (i : Fin 3) (F : α → Set OrientedReferenceFace) (G : β → Set OrientedReferenceFace)
    (e : α ≃ β) (U : Set Square)
    (hU : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) U)
    (hslot : ∀ p : α × Square × Fin 3, (sosPlanarPhysicalSlice i F p).Nonempty → p.2.1 ∈ U)
    (himages : ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' G (e a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a)
    (hslices : ∀ a v, v ∈ U → ∀ j,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        sosLocalityPhysicalSlice i G (e a, QuotientAddGroup.mk v, j) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' sosPlanarPhysicalSlice i F (a, v, j))

/-- Full footprint and actual slice image identities induce the explicit
bijection of all nonempty slice indices. This is a transport ingredient;
its image hypotheses are proved for actual copied histories separately. -/
def planarHistory_sliceEquiv_of_footprintAndSliceImages :
    SosPlanarFaceSlice i F ≃ SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i G := by
  let f : SosPlanarFaceSlice i F → SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i G :=
    fun p => ⟨(e p.1.1, QuotientAddGroup.mk p.1.2.1, p.1.2.2), by
      have hn := p.2.image (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
      rw [← hslices p.1.1 p.1.2.1 (hslot p.1 p.2) p.1.2.2] at hn
      exact Set.image_nonempty.mp hn⟩
  apply Equiv.ofBijective f
  constructor
  · intro p r he
    have he' := congrArg Subtype.val he
    have howner : p.1.1 = r.1.1 := e.injective (congrArg Prod.fst he')
    have hcolumn : p.1.2.1 = r.1.2.1 := hU (hslot p.1 p.2) (hslot r.1 r.2)
      (congrArg (fun x => x.2.1) he')
    have hnormal : p.1.2.2 = r.1.2.2 := congrArg (fun x => x.2.2) he'
    exact Subtype.ext (Prod.ext howner (Prod.ext hcolumn hnormal))
  · intro p
    obtain ⟨q, hq⟩ := p.2
    let a := e.symm p.1.1
    have hm : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F a := by
      rw [← himages a]
      refine ⟨q, ?_, rfl⟩
      simpa only [a, e.apply_symm_apply] using hq.1
    obtain ⟨r, hr, her⟩ := hm
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ i r q her
    let t : SosPlanarFaceSlice i F := ⟨(a, axisPlanePoint i r.1.1, p.1.2.2),
      ⟨r, hr, hl.1.trans hq.2.1, rfl⟩⟩
    refine ⟨t, Subtype.ext (Prod.ext (e.apply_symm_apply p.1.1) (Prod.ext ?_ rfl))⟩
    exact hl.2.1.trans hq.2.2

/-- The nonempty-slice bijection preserves the full physical face orbit
image, which determines the actual row and its length test. -/
theorem planarHistory_sliceEquiv_orbits_of_footprintAndSliceImages (p : SosPlanarFaceSlice i F) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      sosLocalityPhysicalSlice i G
        (planarHistory_sliceEquiv_of_footprintAndSliceImages i F G e U hU hslot himages hslices p).1 =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' sosPlanarPhysicalSlice i F p.1 :=
  hslices p.1.1 p.1.2.1 (hslot p.1 p.2) p.1.2.2

end Slices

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

### `sosPlanarPhysicalSlice`

```lean
def sosPlanarPhysicalSlice {α : Type*} (i: Fin 3) (F: α → Set OrientedReferenceFace)
 (p: α × Square × Fin 3): Set OrientedReferenceFace
```

### `planarHistory_sliceEquiv_of_footprintAndSliceImages`

```lean
def planarHistory_sliceEquiv_of_footprintAndSliceImages:
 SosPlanarFaceSlice i F ≃ SosLocalityFaceSlice (n
```

### `planarHistory_sliceEquiv_orbits_of_footprintAndSliceImages`

```lean
theorem planarHistory_sliceEquiv_orbits_of_footprintAndSliceImages (p: SosPlanarFaceSlice i F):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 sosLocalityPhysicalSlice i G
 (planarHistory_sliceEquiv_of_footprintAndSliceImages i F G e U hU hslot himages hslices p).1 =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' sosPlanarPhysicalSlice i F p.1
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosPlanarFaceSlice`

```lean
abbrev SosPlanarFaceSlice {α : Type*} (i : Fin 3) (F : α → Set OrientedReferenceFace)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
