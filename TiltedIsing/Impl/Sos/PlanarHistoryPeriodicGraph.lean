-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarrierOrbits

/-! # Actual periodic overlap graphs from full footprint orbit images

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Injectivity on the finite planar footprint and
saturation of the actual periodic footprints identify the base graphs.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {S : Set Cube}

/-- Identify the actual periodic overlap graph once its actual member
footprint images and the embedded planar footprint have been established.
This is a geometric transport ingredient, not a source node premise. -/
def planarHistory_periodicGraphIso_of_footprintImages
    (h : SosLocalPlanarHistory φ S) (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (e : h.Defect ≃ HistoryDefect k)
    (himages : ∀ d, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      historyAssignedFootprint k (e d) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint d)
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint) :
    h.overlapGraph ≃g historyOverlapGraph k where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (e a ≠ e b ∧ (historyAssignedFootprint k (e a) ∩ historyAssignedFootprint k (e b)).Nonempty) ↔
      (a ≠ b ∧ (h.assignedFootprint a ∩ h.assignedFootprint b).Nonempty)
    rw [e.injective.ne_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨q, hqa, hqb⟩
      have ha : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint a := by
        rw [← himages a]
        exact ⟨q, hqa, rfl⟩
      have hb : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint b := by
        rw [← himages b]
        exact ⟨q, hqb, rfl⟩
      obtain ⟨r, hr, her⟩ := ha
      obtain ⟨t, ht, het⟩ := hb
      have hrt : r = t := hinj (Set.mem_iUnion.mpr ⟨a, hr⟩)
        (Set.mem_iUnion.mpr ⟨b, ht⟩) (her.trans het.symm)
      exact ⟨r, hr, hrt.symm ▸ ht⟩
    · rintro ⟨q, hqa, hqb⟩
      have ha : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyAssignedFootprint k (e a) := by
        rw [himages a]
        exact ⟨q, hqa, rfl⟩
      have hb : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyAssignedFootprint k (e b) := by
        rw [himages b]
        exact ⟨q, hqb, rfl⟩
      obtain ⟨r, hr, her⟩ := ha
      obtain ⟨t, ht, het⟩ := hb
      exact ⟨r, hr, (planarHistory_historyAssignedFootprint_orbit_iff k (e b) r t
        (her.trans het.symm)).mpr ht⟩

/-- The graph identification retains each complete component footprint
orbit image, rather than only its component label or cardinality. -/
theorem planarHistory_periodicComponent_orbits_of_footprintImages
    (h : SosLocalPlanarHistory φ S) (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (e : h.Defect ≃ HistoryDefect k)
    (himages : ∀ d, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      historyAssignedFootprint k (e d) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint d)
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)
    (C : h.overlapGraph.ConnectedComponent) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' Interface.historyFootprint k
      ((planarHistory_periodicGraphIso_of_footprintImages h k e himages hinj).connectedComponentEquiv C) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.componentFootprint C := by
  let g := planarHistory_periodicGraphIso_of_footprintImages h k e himages hinj
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    let a := g.symm d
    have ha : a ∈ C.supp :=
      SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
    have hed : e a = d := g.apply_symm_apply d
    have hm : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint a := by
      rw [← himages a, hed]
      exact ⟨q, hqd, rfl⟩
    obtain ⟨r, hr, her⟩ := hm
    exact ⟨r, Set.mem_iUnion₂.mpr ⟨a, ha, hr⟩, her⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    have hm : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyAssignedFootprint k (e d) := by
      rw [himages d]
      exact ⟨q, hqd, rfl⟩
    obtain ⟨r, hr, her⟩ := hm
    exact ⟨r, Set.mem_iUnion₂.mpr ⟨g d,
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd, hr⟩, her⟩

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

### `planarHistory_periodicGraphIso_of_footprintImages`

```lean
def planarHistory_periodicGraphIso_of_footprintImages
 (h: SosLocalPlanarHistory φ S) (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (e: h.Defect ≃ HistoryDefect k)
 (himages: ∀ d, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 historyAssignedFootprint k (e d) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint d)
 (hinj: Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint):
 h.overlapGraph ≃g historyOverlapGraph k
```

### `planarHistory_periodicComponent_orbits_of_footprintImages`

```lean
theorem planarHistory_periodicComponent_orbits_of_footprintImages
 (h: SosLocalPlanarHistory φ S) (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (e: h.Defect ≃ HistoryDefect k)
 (himages: ∀ d, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 historyAssignedFootprint k (e d) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.assignedFootprint d)
 (hinj: Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) h.footprint)
 (C: h.overlapGraph.ConnectedComponent):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' Interface.historyFootprint k
 ((planarHistory_periodicGraphIso_of_footprintImages h k e himages hinj).connectedComponentEquiv C) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.componentFootprint C
```

-/
