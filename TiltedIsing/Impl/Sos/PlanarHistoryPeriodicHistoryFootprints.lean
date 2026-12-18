-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicFamilyData

/-! # Full footprint orbit images of the actual copied source history

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Instantiate the complete orbit-image identities
on the actual outer and inner source family members, including the
intermediate reference of the latter.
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

/-- The actual copied source outer footprint has exactly the physical face
orbits of its finite planar counterpart, on the full periodic carrier. -/
theorem planarHistory_copyHistory_outerFootprint_orbits (a : h.OuterDefect)
    (U A : Set Square)
    (hSA : S ⊆ axisPlanePoint 0 ⁻¹' A)
    (hDA : axisDefectSupport 0 a.1.1.1 φ.1 ⊆ A)
    (hU : nbhd2 (axisDefectSupport 0 a.1.1.1 φ.1) ⊆ U)
    (hnear : ∀ x ∈ nbhd2 (axisDefectSupport 0 a.1.1.1 φ.1), ∀ y,
      x = y ∨ SqStarAdj x y → y ∈ U)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ A)
    (hA : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) A) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyOuterFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.outerFootprint a := by
  have he := planarHistory_copiedFootprint_orbits n Θ₁ Θ₂ 0 (sosSmallLocality_surfaceSpin φ) S
    (axisDefectSupport 0 a.1.1.1 φ.1) U A hSA hDA hU hnear hball hA
    (sosSmallLocality_baseState φ S)
  rw [sosSmallLocality_copy_baseState φ S] at he
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    axisReferenceFootprint 0 φ.1 (nbhd2 (axisSupportLift 0
      (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a).1.support)) = _
  rw [planarHistory_copyHistory_outer_support]
  exact he

/-- The actual copied source inner footprint has the full planar footprint
orbit image, using the actual copied intermediate as its reference. -/
theorem planarHistory_copyHistory_innerFootprint_orbits (g : h.InnerDefect)
    (U A : Set Square)
    (hSA : S ⊆ axisPlanePoint 1 ⁻¹' A)
    (hDA : axisDefectSupport 1 g.1.1.1 h.intermediate.1 ⊆ A)
    (hU : nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) ⊆ U)
    (hnear : ∀ x ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1), ∀ y,
      x = y ∨ SqStarAdj x y → y ∈ U)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ A)
    (hA : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) A) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyInnerFootprint
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.innerFootprint g := by
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    axisReferenceFootprint 1 (fun c => (LocalCopy.copy _ _ S h.intermediate).1 (QuotientAddGroup.mk c))
      (nbhd2 (axisSupportLift 1
        (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g).1.support)) = _
  rw [planarHistory_copyHistory_inner_support]
  exact planarHistory_copiedFootprint_orbits n Θ₁ Θ₂ 1 (sosSmallLocality_surfaceSpin φ) S
    (axisDefectSupport 1 g.1.1.1 h.intermediate.1) U A hSA hDA hU hnear hball hA h.intermediate

/-- Intersecting the full copied inner footprint with the actual original
periodic reference preserves its complete planar common-face orbit image. -/
theorem planarHistory_copyHistory_innerCommonFootprint_orbits (g : h.InnerDefect)
    (U A : Set Square)
    (hSA : S ⊆ axisPlanePoint 1 ⁻¹' A)
    (hDA : axisDefectSupport 1 g.1.1.1 h.intermediate.1 ⊆ A)
    (hU : nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) ⊆ U)
    (hnear : ∀ x ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1), ∀ y,
      x = y ∨ SqStarAdj x y → y ∈ U)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ A)
    (hA : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) A) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      (historyInnerFootprint
        (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
        (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g) ∩
        orientedReferenceFaces φ.1) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      (h.innerFootprint g ∩ orientedReferenceFaces φ.1) := by
  apply planarHistory_image_inter_of_invariant
  · exact planarHistory_copyHistory_innerFootprint_orbits φ hφ S T hS hST hT hnb V hSV hstar hV h
      g U A hSA hDA hU hnear hball hA
  · exact planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin φ)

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

### `planarHistory_copyHistory_outerFootprint_orbits`

```lean
theorem planarHistory_copyHistory_outerFootprint_orbits (a: h.OuterDefect)
 (U A: Set Square)
 (hSA: S ⊆ axisPlanePoint 0 ⁻¹' A)
 (hDA: axisDefectSupport 0 a.1.1.1 φ.1 ⊆ A)
 (hU: nbhd2 (axisDefectSupport 0 a.1.1.1 φ.1) ⊆ U)
 (hnear: ∀ x ∈ nbhd2 (axisDefectSupport 0 a.1.1.1 φ.1), ∀ y,
 x = y ∨ SqStarAdj x y → y ∈ U)
 (hball: ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ A)
 (hA: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) A):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyOuterFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_outerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h a) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.outerFootprint a
```

### `planarHistory_copyHistory_innerFootprint_orbits`

```lean
theorem planarHistory_copyHistory_innerFootprint_orbits (g: h.InnerDefect)
 (U A: Set Square)
 (hSA: S ⊆ axisPlanePoint 1 ⁻¹' A)
 (hDA: axisDefectSupport 1 g.1.1.1 h.intermediate.1 ⊆ A)
 (hU: nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) ⊆ U)
 (hnear: ∀ x ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1), ∀ y,
 x = y ∨ SqStarAdj x y → y ∈ U)
 (hball: ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ A)
 (hA: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) A):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyInnerFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.innerFootprint g
```

### `planarHistory_copyHistory_innerCommonFootprint_orbits`

```lean
theorem planarHistory_copyHistory_innerCommonFootprint_orbits (g: h.InnerDefect)
 (U A: Set Square)
 (hSA: S ⊆ axisPlanePoint 1 ⁻¹' A)
 (hDA: axisDefectSupport 1 g.1.1.1 h.intermediate.1 ⊆ A)
 (hU: nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1) ⊆ U)
 (hnear: ∀ x ∈ nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1), ∀ y,
 x = y ∨ SqStarAdj x y → y ∈ U)
 (hball: ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ A)
 (hA: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) A):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 (historyInnerFootprint
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (planarHistory_copyHistory_innerMembers φ hφ S T hS hST hT hnb V hSV hstar hV h g) ∩
 orientedReferenceFaces φ.1) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 (h.innerFootprint g ∩ orientedReferenceFaces φ.1)
```

-/
