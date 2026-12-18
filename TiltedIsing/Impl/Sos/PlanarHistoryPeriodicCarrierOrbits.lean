-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicHistoryFootprints

/-! # Orbit invariance of actual periodic carried footprints

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Actual periodic footprints are saturated under
physical periods, so their overlap graph can be read from full face orbits.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Equal actual oriented face orbits differ by one complete physical
period, with unchanged normal and occupied-side labels. -/
theorem planarHistory_faceOrbit_eq_period (n Θ₁ Θ₂ : ℕ+) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    ∃ p : Square, q = sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) r := by
  have hc := congrArg (fun x => x.1.1) he
  have hp : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  obtain ⟨p, hp⟩ := hp
  refine ⟨p, Prod.ext (Prod.ext ?_ (congrArg (fun x => x.1.2) he)) (congrArg (fun x => x.2) he)⟩
  change q.1.1 = r.1.1 + physicalPeriods n Θ₁ Θ₂ p
  rw [hp]
  abel

/-- A genuine periodic surface's face test is period invariant. -/
theorem planarHistory_surfaceFace_period {n Θ₁ Θ₂ : ℕ+}
    (τ : PeriodicTorusSurface n Θ₁ Θ₂) (p : Square) (q : OrientedReferenceFace) :
    sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ orientedReferenceFaces τ.1 ↔
      q ∈ orientedReferenceFaces τ.1 :=
  planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin τ) _ _
    (planarHistory_orientedFace_period n Θ₁ Θ₂ p q)

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Actual source outer footprint membership is invariant under physical periods. -/
theorem planarHistory_historyOuterFootprint_period (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect h) (p : Square) (q : OrientedReferenceFace) :
    sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ historyOuterFootprint h a ↔
      q ∈ historyOuterFootprint h a :=
  planarHistory_periodicFootprint_period n Θ₁ Θ₂ 0 (sosSmallLocality_surfaceSpin φ) a.1.support p q

/-- Actual source inner footprint membership is invariant at its actual
intermediate periodic reference. -/
theorem planarHistory_historyInnerFootprint_period (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) (p : Square) (q : OrientedReferenceFace) :
    sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ historyInnerFootprint h g ↔
      q ∈ historyInnerFootprint h g :=
  planarHistory_periodicFootprint_period n Θ₁ Θ₂ 1
    (sosSmallLocality_surfaceSpin ⟨h.intermediate, h.intermediatePeriodic⟩) g.1.support p q

/-- The complete creating-owner carrier commutes with simultaneous
physical period translation of the input and carried face. -/
theorem planarHistory_historyFaceCarrier_period (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (p : Square) (q r : OrientedReferenceFace) :
    sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) r ∈
      historyFaceCarrier h (sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q) ↔
      r ∈ historyFaceCarrier h q := by
  have hH := planarHistory_surfaceFace_period ⟨h.intermediate, h.intermediatePeriodic⟩ p q
  have hφ := planarHistory_surfaceFace_period φ p q
  have ha (a : HistoryOuterDefect h) :
      sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ orientedReferenceFaces a.1.configuration ↔
        q ∈ orientedReferenceFaces a.1.configuration :=
    planarHistory_surfaceFace_period (sosSmallLocality_axisDefectSurface a.1) p q
  change ((_ = _ ∧ _ ∧ _) ∨ ∃ a : HistoryOuterDefect h, (_ ∧ _) ∧ _) ↔
    ((r = q ∧ _ ∧ _) ∨ ∃ a : HistoryOuterDefect h, (_ ∧ _) ∧ _)
  rw [(sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p)).injective.eq_iff]
  simp only [hH, hφ, ha, planarHistory_historyOuterFootprint_period]

/-- Actual carried inner footprints are saturated under the full physical
period lattice, including every creating owner's outer footprint. -/
theorem planarHistory_historyCarriedFootprint_period (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) (p : Square) (r : OrientedReferenceFace) :
    sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) r ∈ historyCarriedFootprint h g ↔
      r ∈ historyCarriedFootprint h g := by
  constructor
  · intro hr
    obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨q, rfl⟩ := (sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p)).surjective q
    exact Set.mem_iUnion₂.mpr ⟨q, (planarHistory_historyInnerFootprint_period h g p q).mp hq,
      (planarHistory_historyFaceCarrier_period h p q r).mp hr⟩
  · intro hr
    obtain ⟨q, hq, hr⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion₂.mpr ⟨sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q,
      (planarHistory_historyInnerFootprint_period h g p q).mpr hq,
      (planarHistory_historyFaceCarrier_period h p q r).mpr hr⟩

/-- Every actual source assigned footprint is determined by physical face
orbits, with no chosen fundamental-domain representative. -/
theorem planarHistory_historyAssignedFootprint_orbit_iff (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : HistoryDefect h) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    q ∈ historyAssignedFootprint h d ↔ r ∈ historyAssignedFootprint h d := by
  obtain ⟨p, rfl⟩ := planarHistory_faceOrbit_eq_period n Θ₁ Θ₂ q r he
  cases d with
  | inl a => exact planarHistory_historyOuterFootprint_period h a p r
  | inr g => exact planarHistory_historyCarriedFootprint_period h g p r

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

### `planarHistory_faceOrbit_eq_period`

```lean
theorem planarHistory_faceOrbit_eq_period (n Θ₁ Θ₂ : ℕ+) (q r: OrientedReferenceFace)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r):
 ∃ p: Square, q = sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) r
```

### `planarHistory_surfaceFace_period`

```lean
theorem planarHistory_surfaceFace_period {n Θ₁ Θ₂ : ℕ+}
 (τ : PeriodicTorusSurface n Θ₁ Θ₂) (p: Square) (q: OrientedReferenceFace):
 sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ orientedReferenceFaces τ.1 ↔
 q ∈ orientedReferenceFaces τ.1
```

### `planarHistory_historyOuterFootprint_period`

```lean
theorem planarHistory_historyOuterFootprint_period (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (a: HistoryOuterDefect h) (p: Square) (q: OrientedReferenceFace):
 sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ historyOuterFootprint h a ↔
 q ∈ historyOuterFootprint h a
```

### `planarHistory_historyInnerFootprint_period`

```lean
theorem planarHistory_historyInnerFootprint_period (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (g: HistoryInnerDefect h) (p: Square) (q: OrientedReferenceFace):
 sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q ∈ historyInnerFootprint h g ↔
 q ∈ historyInnerFootprint h g
```

### `planarHistory_historyFaceCarrier_period`

```lean
theorem planarHistory_historyFaceCarrier_period (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (p: Square) (q r: OrientedReferenceFace):
 sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) r ∈
 historyFaceCarrier h (sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) q) ↔
 r ∈ historyFaceCarrier h q
```

### `planarHistory_historyCarriedFootprint_period`

```lean
theorem planarHistory_historyCarriedFootprint_period (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (g: HistoryInnerDefect h) (p: Square) (r: OrientedReferenceFace):
 sosLocalityFaceShift (physicalPeriods n Θ₁ Θ₂ p) r ∈ historyCarriedFootprint h g ↔
 r ∈ historyCarriedFootprint h g
```

### `planarHistory_historyAssignedFootprint_orbit_iff`

```lean
theorem planarHistory_historyAssignedFootprint_orbit_iff (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (d: HistoryDefect h) (q r: OrientedReferenceFace)
 (he: quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r):
 q ∈ historyAssignedFootprint h d ↔ r ∈ historyAssignedFootprint h d
```

-/
