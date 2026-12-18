-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicRetainedUnions

/-! # The actual periodic deterministic enlargement is the planar image

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The correspondence preserves
both retained tubes and the uncovered original remainder. It uses the
actual source piece family, rather than a replacement witness family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicEnlargementTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Injectivity on a full carrier commutes with removal of any subcarrier. -/
theorem planarHistory_image_diff_of_subset {X Y : Type*} (f : X → Y)
    (A B : Set X) (hB : B ⊆ A) (hinj : Set.InjOn f A) :
    f '' (A \ B) = (f '' A) \ (f '' B) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hx.2 ((hinj (hB hy) hx.1 he) ▸ hy)
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun hb => hn ⟨x, hb, rfl⟩⟩, rfl⟩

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

/-- All retained planar slices are part of the actual original component. -/
theorem planarHistory_retainedTiles_subset_component (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) : h.retainedSliceTiles hS C L ⊆ (h.componentTiles hS C : Set _) := by
  rw [planarHistory_retainedSliceTiles_eq_incidenceUnion]
  intro t ht
  obtain ⟨p, _, ht⟩ := Set.mem_iUnion₂.mp ht
  exact planarHistory_componentSliceTiles_subset h hS p ht

/-- The source remainder is the projection of exactly the uncovered
planar footprint, since its full physical component embeds. -/
theorem planarHistory_copyHistory_remainder (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (hL : 1 < L) :
    let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
    (periodicRowRemainder n Θ₁ Θ₂ (sosStackCoverComponentPeriodicTiles k D)
      (sosStackCoverComponentPeriodicPieces k D) L : Set _) =
    projectPeriodicTile n Θ₁ Θ₂ '' ((h.componentTiles hS C : Set _) \ h.retainedSliceTiles hS C L) := by
  dsimp only
  unfold periodicRowRemainder
  rw [Finset.coe_sdiff, planarHistory_copyHistory_retainedTiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C L hL,
    planarHistory_copyHistory_componentTiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C, Finset.coe_image]
  exact (planarHistory_image_diff_of_subset _ _ _
    (planarHistory_retainedTiles_subset_component φ S hS h C L)
    (planarHistory_copyHistory_componentTile_injective φ hφ S hS h hinj C)).symm

/-- The source's complete deterministic periodic enlargement equals the
projection of the literal planar retained-slice enlargement. -/
theorem planarHistory_copyHistory_enlargement (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (hL : 1 < L) (R : ℝ) :
    let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
      (sosStackCoverComponentPeriodicTiles k D) (sosStackCoverComponentPeriodicPieces k D) L R =
    projectPeriodicTile n Θ₁ Θ₂ '' h.sliceEnlargement hS C L R := by
  dsimp only
  unfold periodicStackEnlargement SosLocalPlanarHistory.sliceEnlargement
  rw [planarHistory_copyHistory_retainedTubes φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C L hL R,
    planarHistory_copyHistory_remainder φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C L hL, Set.image_union]

/-- The actual selected source component pattern, in both source branches,
is the projected literal planar selected component pattern. -/
theorem planarHistory_copyHistory_selectedPattern (β : ℝ)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL : 1 < historyLength β)
    (C : h.overlapGraph.ConnectedComponent) :
    (sosEnlargedComponentPattern B (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C) : Set _) =
      projectPeriodicTile n Θ₁ Θ₂ '' h.selectedPattern hS β C := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  have hi := planarHistory_copyHistory_highExcess_iff φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β C
  by_cases hh : ((h.componentTiles hS C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C
  · have hs : ((sosStackCoverComponentPeriodicTiles k D).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess k D := hi.mpr hh
    change (↑(sosEnlargedComponentPattern B k D) : Set (PeriodicTile n Θ₁ Θ₂)) = _
    simp only [sosEnlargedComponentPattern, dif_pos hs,
      SosLocalPlanarHistory.selectedPattern, if_pos hh]
    rw [planarHistory_copyHistory_componentTiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C, Finset.coe_image]
  · have hs := mt hi.mp hh
    have hw := sosEnlargedComponentPattern_isWitness_of_lowExcess B k D (lt_of_not_ge hs)
    change (↑(sosEnlargedComponentPattern B k D) : Set (PeriodicTile n Θ₁ Θ₂)) = _
    rw [hw.construction]
    simp only [SosLocalPlanarHistory.selectedPattern, if_neg hh]
    exact planarHistory_copyHistory_enlargement φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C (historyLength β) hL (historyRadius β)

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual finite-history transport

The statements below are verbatim in their enclosing namespace and
section-variable context. They are proved construction declarations;
source thresholds and source-node quantifiers are not replaced by helper
embedding hypotheses.

* `φ`, `ψ` are actual ended monotone planar references. `Q`, `P.tiles`
 denote the finite lozenge pattern. `hQφ`, `hQψ`, `hφ` place it in the
 containing tilings; `hconn` or `P.connected` is exactly connectedness
 of the induced honeycomb graph on its complete triangle support.
* `h`, `a`, `g`, `d`, `C` are actual complete histories, actual unordered
 stage members and actual carried-overlap components. Window and
 realization witnesses are absent from their counting carrier.
* `hR` is the source scale regime `2 ≤ historyRadius β`. Declarations
 named `of_radius` explicitly expose that construction regime. `hL`
 is the source long-row regime when comparing retained periodic rows.
* Finite windows and transverse embedding records are helper construction
 data; they are to be obtained smallness for the source node.
* `K` is the one integral diagonal displacement of a connected lifted
 pattern. `v` is a general physical translation; owner and transverse-slot
 displacements retain each actual sorting axis and face normal.
* `L`, `U`, `hbox` express the coordinate bounding box of actual
 prescribed physical reference faces. `hP` bounds complete assigned
 footprints. Intermediate normal dots and retained state orders supply
 the quantitative sandwiches; their conclusions bound actual changes.
* Every component-energy conclusion uses the physical isolated bond
 sums and the actual intermediate inner reference. Every slice/tube
 conclusion retains the full interval, center carrier and positive-area
 closure. Exact unions remove repeated incidences only at the set level.
* `summandIncluded` is exactly the nonempty connected enlarged graph
 with prescribed exact union. `summandThin` is exactly the source
 high-excess mass threshold, and fat is its complement.
* `SosPlanarHistoryPattern.extendable` is a property, not another
 reference counting label. `sosPlanarEnlargedParts` evaluates the
 literal full/thin/fat history sums in one auxiliary containing reference;
 `eq_literal` and `historyEquiv_data` eliminate that reference choice.

### `planarHistory_image_diff_of_subset`

```lean
theorem planarHistory_image_diff_of_subset {X Y: Type*} (f: X → Y)
 (A B: Set X) (hB: B ⊆ A) (hinj: Set.InjOn f A):
 f '' (A \ B) = (f '' A) \ (f '' B)
```

### `planarHistory_retainedTiles_subset_component`

```lean
theorem planarHistory_retainedTiles_subset_component (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ): h.retainedSliceTiles hS C L ⊆ (h.componentTiles hS C: Set _)
```

### `planarHistory_copyHistory_remainder`

```lean
theorem planarHistory_copyHistory_remainder (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (hL: 1 < L):
 let k
```

### `planarHistory_copyHistory_enlargement`

```lean
theorem planarHistory_copyHistory_enlargement (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (hL: 1 < L) (R: ℝ):
 let k
```

### `planarHistory_copyHistory_selectedPattern`

```lean
theorem planarHistory_copyHistory_selectedPattern (β : ℝ)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL: 1 < historyLength β)
 (C: h.overlapGraph.ConnectedComponent):
 (sosEnlargedComponentPattern B (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 ((planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C): Set _) =
 projectPeriodicTile n Θ₁ Θ₂ '' h.selectedPattern hS β C
```

-/
