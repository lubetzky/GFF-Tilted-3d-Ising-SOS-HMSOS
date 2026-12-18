-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicInnerSheet
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarrierOrbits

/-! # Confined physical representatives of actual intermediate face orbits

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A new intermediate face touches an actual
changed cube. Translating that cube to its confined physical representative
translates the complete face into one fixed neighbor window. Common inner
faces use the prescribed reference-pattern lift instead.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicIntermediateFacesFaceEq : DecidableEq OrientedReferenceFace := Classical.decEq _
local instance planarHistoryPeriodicIntermediateFacesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Base cubes of every face incident to a cube in the window. -/
def planarHistory_faceNeighborWindow (W : Finset Cube) : Finset Cube :=
  W ∪ W.biUnion (fun c => Finset.univ.image (fun j : Fin 3 => c - TiltedIsing.unitVec j))

/-- The complete actual oriented reference faces based in a finite window. -/
def planarHistory_windowFaceMask (H : Cube → Bool) (W : Finset Cube) : Finset OrientedReferenceFace :=
  ((W.product (Finset.univ : Finset (Fin 3))).product (Finset.univ : Finset Bool)).filter
    (fun q => q ∈ orientedReferenceFaces H)

/-- Finite mask membership is exactly its actual face test and base-window test. -/
theorem planarHistory_mem_windowFaceMask (H : Cube → Bool) (W : Finset Cube)
    (q : OrientedReferenceFace) :
    q ∈ planarHistory_windowFaceMask H W ↔ q.1.1 ∈ W ∧ q ∈ orientedReferenceFaces H := by
  constructor
  · intro hq
    have hm := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).1, hm.2⟩
  · rintro ⟨hqW, hq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hqW, Finset.mem_univ _⟩, Finset.mem_univ _⟩, hq⟩

/-- Every new actual periodic intermediate face has a full physical
face-orbit representative adjacent to a confined actual changed cube. -/
theorem planarHistory_periodicNewFace_representative {n Θ₁ Θ₂ : ℕ+}
    (τ : Cube → Bool) (H : PeriodicTorusSurface n Θ₁ Θ₂) (W : Finset Cube)
    (hchanges : ∀ c, H.1 c ≠ τ c → (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W : Set Cube))
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces H.1 \ orientedReferenceFaces τ) :
    ∃ r ∈ planarHistory_windowFaceMask H.1 (planarHistory_faceNeighborWindow W),
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
  have hc : H.1 q.1.1 ≠ τ q.1.1 ∨ H.1 (q.1.1 + TiltedIsing.unitVec q.1.2) ≠
      τ (q.1.1 + TiltedIsing.unitVec q.1.2) :=
    sosSmallLocality_newFace_incident_change τ H.1 {c | H.1 c ≠ τ c}
      (fun _ hc => not_not.mp hc) q hq
  have hs : ∃ c, (c = q.1.1 ∨ c = q.1.1 + TiltedIsing.unitVec q.1.2) ∧ H.1 c ≠ τ c := by
    rcases hc with hc | hc
    · exact ⟨q.1.1, Or.inl rfl, hc⟩
    · exact ⟨q.1.1 + TiltedIsing.unitVec q.1.2, Or.inr rfl, hc⟩
  obtain ⟨c, hcside, hc⟩ := hs
  obtain ⟨x, hxW, hxc⟩ := hchanges c hc
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxc
  let δ := physicalPeriods n Θ₁ Θ₂ p
  have hcx : c + δ = x := by dsimp only [δ]; rw [hp]; abel
  let r := sosLocalityFaceShift δ q
  have her : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q :=
    planarHistory_orientedFace_period n Θ₁ Θ₂ p q
  have hr : r ∈ orientedReferenceFaces H.1 :=
    (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin H) r q her).mpr hq.1
  refine ⟨r, (planarHistory_mem_windowFaceMask _ _ r).mpr ⟨?_, hr⟩, her⟩
  rcases hcside with rfl | rfl
  · change q.1.1 + δ ∈ planarHistory_faceNeighborWindow W
    rw [hcx]
    exact Finset.mem_union_left _ hxW
  · have he : r.1.1 = x - TiltedIsing.unitVec q.1.2 := by
      change q.1.1 + δ = x - TiltedIsing.unitVec q.1.2
      rw [← hcx]
      abel
    rw [he]
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨x, hxW, Finset.mem_image.mpr ⟨q.1.2, Finset.mem_univ _, rfl⟩⟩

/-- Every actual inner-reference footprint orbit has a physical
representative in the confined actual intermediate mask. -/
theorem planarHistory_periodicInnerFootprint_representatives {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
    (W : Finset Cube)
    (hAW : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, q.1.1 ∈ W)
    (hchanges : ∀ c, h.intermediate c ≠ φ.1 c →
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W : Set Cube)) :
    ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ planarHistory_windowFaceMask h.intermediate (planarHistory_faceNeighborWindow W),
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
  intro g q hq
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · have hcar : q ∈ historyCarriedFootprint h g :=
      Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hq.1, hqφ⟩⟩
    have ht := planarHistory_periodicFootprint_subset_of_summandIncluded B h _ hi (Sum.inr g) q hcar
    obtain ⟨r, hr, her⟩ := planarHistory_periodicPatternFace_representative φ hφ Q hQ q hqφ ht
    have hrA : r ∈ planarHistory_periodicPatternFaces φ hφ Q := by
      change r ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _)
      rw [planarHistory_periodicPatternFaces_coe]
      exact hr
    have hrH : r ∈ orientedReferenceFaces h.intermediate :=
      (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂
        (sosSmallLocality_surfaceSpin ⟨h.intermediate, h.intermediatePeriodic⟩) r q her).mpr hq.1
    exact ⟨r, (planarHistory_mem_windowFaceMask _ _ r).mpr
      ⟨Finset.mem_union_left _ (hAW r hrA), hrH⟩, her⟩
  · exact planarHistory_periodicNewFace_representative φ.1 ⟨h.intermediate, h.intermediatePeriodic⟩ W
      hchanges q ⟨hq.1, hqφ⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicIntermediateFaces

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_faceNeighborWindow`

```lean
def planarHistory_faceNeighborWindow (W: Finset Cube): Finset Cube
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_windowFaceMask`

```lean
def planarHistory_windowFaceMask (H: Cube → Bool) (W: Finset Cube): Finset OrientedReferenceFace
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_mem_windowFaceMask`

```lean
theorem planarHistory_mem_windowFaceMask (H: Cube → Bool) (W: Finset Cube)
 (q: OrientedReferenceFace):
 q ∈ planarHistory_windowFaceMask H W ↔ q.1.1 ∈ W ∧ q ∈ orientedReferenceFaces H
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicNewFace_representative`

```lean
theorem planarHistory_periodicNewFace_representative {n Θ₁ Θ₂ : ℕ+}
 (τ : Cube → Bool) (H: PeriodicTorusSurface n Θ₁ Θ₂) (W: Finset Cube)
 (hchanges: ∀ c, H.1 c ≠ τ c → (QuotientAddGroup.mk c: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W: Set Cube))
 (q: OrientedReferenceFace) (hq: q ∈ orientedReferenceFaces H.1 \ orientedReferenceFaces τ):
 ∃ r ∈ planarHistory_windowFaceMask H.1 (planarHistory_faceNeighborWindow W),
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicInnerFootprint_representatives`

```lean
theorem planarHistory_periodicInnerFootprint_representatives {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hi: sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
 (W: Finset Cube)
 (hAW: ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, q.1.1 ∈ W)
 (hchanges: ∀ c, h.intermediate c ≠ φ.1 c →
 (QuotientAddGroup.mk c: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W: Set Cube)):
 ∀ g: HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
 ∃ r ∈ planarHistory_windowFaceMask h.intermediate (planarHistory_faceNeighborWindow W),
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
