-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicTileInjection

/-! # Actual copied component size and high-excess tests

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Embedded physical footprints
retain their lozenge cardinalities. Together with the energy identity
this identifies the actual source high/low branch test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicComponentTestsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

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

include hφ hinj in
/-- Every full component lozenge projects injectively whenever the full
physical planar history footprint embeds into the actual face quotient. -/
theorem planarHistory_copyHistory_componentTile_injective
    (C : h.overlapGraph.ConnectedComponent) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (h.componentTiles hS C : Set _) := by
  apply (planarHistory_tileProjection_injective_of_faceOrbit_injective φ hφ
    h.footprint h.footprint_subset hinj).mono
  simp only [SosLocalPlanarHistory.componentTiles, Finset.coe_image, Set.Finite.coe_toFinset]
  apply Set.image_mono
  intro q hq
  rw [h.footprint_eq_components]
  exact Set.mem_iUnion.mpr ⟨C, hq⟩

/-- The actual source base component and its planar lift have the same
number of distinct lozenges. -/
theorem planarHistory_copyHistory_componentCard
    (C : h.overlapGraph.ConnectedComponent) :
    (sosStackCoverComponentPeriodicTiles
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)).card =
      (h.componentTiles hS C).card := by
  rw [planarHistory_copyHistory_componentTiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C]
  exact Finset.card_image_iff.mpr
    (planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C)

/-- The actual periodic high-excess test is exactly the physical planar
high-excess test; neither implication is assumed as a comparison premise. -/
theorem planarHistory_copyHistory_highExcess_iff
    (β : ℝ) (C : h.overlapGraph.ConnectedComponent) :
    (((sosStackCoverComponentPeriodicTiles
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)).card : ℝ) /
        Real.sqrt β ≤ sosComponentTotalExcess (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)) ↔
    ((h.componentTiles hS C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C := by
  rw [planarHistory_copyHistory_componentCard φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C,
    planarHistory_copyHistory_componentExcess φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C]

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

### `planarHistory_copyHistory_componentTile_injective`

```lean
theorem planarHistory_copyHistory_componentTile_injective
 (C: h.overlapGraph.ConnectedComponent):
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (h.componentTiles hS C: Set _)
```

### `planarHistory_copyHistory_componentCard`

```lean
theorem planarHistory_copyHistory_componentCard
 (C: h.overlapGraph.ConnectedComponent):
 (sosStackCoverComponentPeriodicTiles
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)).card =
 (h.componentTiles hS C).card
```

### `planarHistory_copyHistory_highExcess_iff`

```lean
theorem planarHistory_copyHistory_highExcess_iff
 (β : ℝ) (C: h.overlapGraph.ConnectedComponent):
 (((sosStackCoverComponentPeriodicTiles
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)).card: ℝ) /
 Real.sqrt β ≤ sosComponentTotalExcess (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C)) ↔
 ((h.componentTiles hS C).card: ℝ) / Real.sqrt β ≤ h.componentExcess C
```

-/
