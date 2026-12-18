-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicGraph

/-! # Full carried-footprint orbit images under actual copying

Definition 3.14 [`def:history-footprint`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Creating-owner tests are read
on complete embedded inner faces; every owner is retained in the orbit
image identity, without a creating-owner choice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {S : Set Cube}

/-- Actual inner footprint membership is determined by physical face orbits. -/
theorem planarHistory_historyInnerFootprint_orbit_iff (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect k) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ historyInnerFootprint k g ↔ r ∈ historyInnerFootprint k g := by
  obtain ⟨p, rfl⟩ := planarHistory_faceOrbit_eq_period n Θ₁ Θ₂ q r he
  exact planarHistory_historyInnerFootprint_period k g p r

/-- Actual creating-owner added-face membership is determined by its full
periodic face orbit, including the occupied-side label. -/
theorem planarHistory_historyOuterAdded_orbit_iff (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect k) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ axisDefectAddedFaces a.1 ↔ r ∈ axisDefectAddedFaces a.1 := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr
    (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂
      (sosSmallLocality_surfaceSpin (sosSmallLocality_axisDefectSurface a.1)) q r he)
    (not_congr (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin φ) q r he))

/-- Present all local creating owners by their actual family members. -/
theorem planarHistory_localCarrier_mem_iff (h : SosLocalPlanarHistory φ S)
    (q r : OrientedReferenceFace) :
    r ∈ h.faceCarrier q ↔
      (r = q ∧ q ∈ orientedReferenceFaces h.intermediate.1 ∩ orientedReferenceFaces φ.1) ∨
      ∃ a : h.OuterDefect, q ∈ orientedReferenceFaces a.1.1.1 \ orientedReferenceFaces φ.1 ∧
        r ∈ h.outerFootprint a := by
  constructor
  · rintro (hr | ⟨d, hd, hq, hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨⟨d, hd⟩, hq, hr⟩
  · rintro (hr | ⟨a, hq, hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨a.1, a.2, hq, hr⟩

/-- The complete actual carried inner footprint has the planar orbit image
once actual member copying, full outer/inner footprint images, and the
embedded inner-face endpoints have been established. This named helper
exposes those ingredients; it does not add premises to a source node. -/
theorem planarHistory_carriedFootprint_orbits_of_copyData
    (h : SosLocalPlanarHistory φ S) (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (T : Set Cube) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (eO : h.OuterDefect ≃ HistoryOuterDefect k) (eI : h.InnerDefect ≃ HistoryInnerDefect k)
    (hcfg : ∀ a, (eO a).1.configuration =
      fun c => (LocalCopy.copy _ _ S a.1.1).1 (QuotientAddGroup.mk c))
    (hO : ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyOuterFootprint k (eO a) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.outerFootprint a)
    (hI : ∀ g, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyInnerFootprint k (eI g) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.innerFootprint g)
    (hfaces : ∀ g, ∀ q ∈ h.innerFootprint g, q.1.1 ∈ T ∧
      q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)
    (g : h.InnerDefect) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyCarriedFootprint k (eI g) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.carriedFootprint g := by
  have hcopy (a : h.OuterDefect) (q : OrientedReferenceFace) (hq : q ∈ h.innerFootprint g) :
      q ∈ orientedReferenceFaces (eO a).1.configuration ↔ q ∈ orientedReferenceFaces a.1.1.1 := by
    rw [hcfg a]
    exact sosSmallLocality_copy_orientedFace n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin φ) S T hST hT
      a.1.1 q (hfaces g q hq).1 (hfaces g q hq).2
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨q, hq, hqr⟩ := Set.mem_iUnion₂.mp hr
    have hqim : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.innerFootprint g := by
      rw [← hI g]
      exact ⟨q, hq, rfl⟩
    obtain ⟨u, hu, heu⟩ := hqim
    rcases hqr with hcommon | ⟨a, hnew, hra⟩
    · have hφu := (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂
        (sosSmallLocality_surfaceSpin φ) u q heu).mpr hcommon.2.2
      refine ⟨u, Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩, ?_⟩
      · exact (planarHistory_localCarrier_mem_iff h u u).mpr (Or.inl ⟨rfl, hu.1, hφu⟩)
      · exact heu.trans (congrArg (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) hcommon.1.symm)
    · obtain ⟨a, rfl⟩ := eO.surjective a
      have hnewu := (planarHistory_historyOuterAdded_orbit_iff k (eO a) u q heu).mpr hnew
      have hrim : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.outerFootprint a := by
        rw [← hO a]
        exact ⟨r, hra, rfl⟩
      obtain ⟨v, hv, hev⟩ := hrim
      refine ⟨v, Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩, hev⟩
      exact (planarHistory_localCarrier_mem_iff h u v).mpr
        (Or.inr ⟨a, ⟨(hcopy a u hu).mp hnewu.1, hnewu.2⟩, hv⟩)
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨q, hq, hqr⟩ := Set.mem_iUnion₂.mp hr
    have hqim : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyInnerFootprint k (eI g) := by
      rw [hI g]
      exact ⟨q, hq, rfl⟩
    obtain ⟨u, hu, heu⟩ := hqim
    rcases (planarHistory_localCarrier_mem_iff h q r).mp hqr with hcommon | ⟨a, hnew, hra⟩
    · have hφu := (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂
        (sosSmallLocality_surfaceSpin φ) u q heu).mpr hcommon.2.2
      refine ⟨u, Set.mem_iUnion₂.mpr ⟨u, hu, Or.inl ⟨rfl, hu.1, hφu⟩⟩, ?_⟩
      exact heu.trans (congrArg (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) hcommon.1.symm)
    · have hnewq : q ∈ axisDefectAddedFaces (eO a).1 := ⟨(hcopy a q hq).mpr hnew.1, hnew.2⟩
      have hnewu := (planarHistory_historyOuterAdded_orbit_iff k (eO a) u q heu).mpr hnewq
      have hrim : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyOuterFootprint k (eO a) := by
        rw [hO a]
        exact ⟨r, hra, rfl⟩
      obtain ⟨v, hv, hev⟩ := hrim
      exact ⟨v, Set.mem_iUnion₂.mpr ⟨u, hu, Or.inr ⟨eO a, hnewu, hv⟩⟩, hev⟩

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

### `planarHistory_historyInnerFootprint_orbit_iff`

```lean
theorem planarHistory_historyInnerFootprint_orbit_iff (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (g: HistoryInnerDefect k) (q r: OrientedReferenceFace)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r):
 q ∈ historyInnerFootprint k g ↔ r ∈ historyInnerFootprint k g
```

### `planarHistory_historyOuterAdded_orbit_iff`

```lean
theorem planarHistory_historyOuterAdded_orbit_iff (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (a: HistoryOuterDefect k) (q r: OrientedReferenceFace)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r):
 q ∈ axisDefectAddedFaces a.1 ↔ r ∈ axisDefectAddedFaces a.1
```

### `planarHistory_localCarrier_mem_iff`

```lean
theorem planarHistory_localCarrier_mem_iff (h: SosLocalPlanarHistory φ S)
 (q r: OrientedReferenceFace):
 r ∈ h.faceCarrier q ↔
 (r = q ∧ q ∈ orientedReferenceFaces h.intermediate.1 ∩ orientedReferenceFaces φ.1) ∨
 ∃ a: h.OuterDefect, q ∈ orientedReferenceFaces a.1.1.1 \ orientedReferenceFaces φ.1 ∧
 r ∈ h.outerFootprint a
```

### `planarHistory_carriedFootprint_orbits_of_copyData`

```lean
theorem planarHistory_carriedFootprint_orbits_of_copyData
 (h: SosLocalPlanarHistory φ S) (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (T: Set Cube) (hST: S ⊆ T)
 (hT: Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
 (eO: h.OuterDefect ≃ HistoryOuterDefect k) (eI: h.InnerDefect ≃ HistoryInnerDefect k)
 (hcfg: ∀ a, (eO a).1.configuration =
 fun c => (LocalCopy.copy _ _ S a.1.1).1 (QuotientAddGroup.mk c))
 (hO: ∀ a, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyOuterFootprint k (eO a) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.outerFootprint a)
 (hI: ∀ g, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyInnerFootprint k (eI g) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.innerFootprint g)
 (hfaces: ∀ g, ∀ q ∈ h.innerFootprint g, q.1.1 ∈ T ∧
 q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)
 (g: h.InnerDefect):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyCarriedFootprint k (eI g) =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' h.carriedFootprint g
```

-/
