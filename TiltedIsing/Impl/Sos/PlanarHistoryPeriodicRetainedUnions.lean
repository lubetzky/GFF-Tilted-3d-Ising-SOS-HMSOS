-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryIncidenceEnlargement

/-! # Complete retained tile and tube unions under actual periodic copying

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both terms entering the
source deterministic enlargement retain exactly their planar orbit images.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicRetainedUnionsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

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

/-- The actual source's removed retained rows are exactly the projected
retained planar incidence tiles, with multiplicities removed only by union. -/
theorem planarHistory_copyHistory_retainedTiles (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (hL : 1 < L) :
    let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
    (((retainedRows (sosStackCoverComponentPeriodicPieces k D) L).biUnion
      (fun i => projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces k D i))) : Set _) =
    projectPeriodicTile n Θ₁ Θ₂ '' h.retainedSliceTiles hS C L := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let E := planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C
  let pieces := sosStackCoverComponentPeriodicPieces k D
  have hret (p) := planarHistory_copyHistory_retainedPiece_iff φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C L hL p
  have htile (p) := planarHistory_copyHistory_pieceEquiv_tiles φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p
  change (↑((retainedRows pieces L).biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i))) : Set (PeriodicTile n Θ₁ Θ₂)) = _
  ext r
  constructor
  · intro hr
    obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨p, rfl⟩ := E.surjective i
    rw [htile] at hr
    obtain ⟨t, ht, her⟩ := Finset.mem_image.mp hr
    refine ⟨t, ?_, her⟩
    rw [planarHistory_retainedSliceTiles_eq_incidenceUnion]
    exact Set.mem_iUnion₂.mpr ⟨p, (hret p).mp hi, ht⟩
  · rintro ⟨t, ht, rfl⟩
    rw [planarHistory_retainedSliceTiles_eq_incidenceUnion] at ht
    obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp ht
    apply Finset.mem_biUnion.mpr
    refine ⟨E p, (hret p).mpr hp, ?_⟩
    rw [htile]
    exact Finset.mem_image.mpr ⟨t, ht, rfl⟩

/-- The complete source retained-tube union is exactly the projection
of the literal planar retained-tube union. -/
theorem planarHistory_copyHistory_retainedTubes (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (hL : 1 < L) (R : ℝ) :
    let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
    let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
    (⋃ j : ↥(retainedRows (sosStackCoverComponentPeriodicPieces k D) L),
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
        (retainedRow (sosStackCoverComponentPeriodicPieces k D) L j) R) =
    projectPeriodicTile n Θ₁ Θ₂ ''
      (⋃ d, ⋃ v, ⋃ (_ : h.retainedSlice hS C L d v), h.sliceTube hS d v R) := by
  let k := (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
  let D := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv C
  let E := planarHistory_copyHistory_pieceEquiv φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C
  let pieces := sosStackCoverComponentPeriodicPieces k D
  have hret (p) := planarHistory_copyHistory_retainedPiece_iff φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C L hL p
  change (⋃ j : ↥(retainedRows pieces L),
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) (retainedRow pieces L j) R) = _
  rw [planarHistory_retainedTubes_eq_incidenceUnion]
  ext r
  rw [mem_periodicRetainedTubeUnion_iff]
  constructor
  · rintro ⟨i, J, hi, hlen, hr⟩
    obtain ⟨p, rfl⟩ := E.surjective i
    have hp := (hret p).mp ((mem_retainedRows_iff_exists pieces L (E p)).mpr ⟨J, hi, hlen⟩)
    rw [planarHistory_copyHistory_pieceTube φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p J hi R] at hr
    obtain ⟨t, ht, her⟩ := hr
    exact ⟨t, Set.mem_iUnion₂.mpr ⟨p, hp, ht⟩, her⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨p, hp, ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨J, hi, hlen⟩ := (mem_retainedRows_iff_exists pieces L (E p)).mp ((hret p).mpr hp)
    refine ⟨E p, J, hi, hlen, ?_⟩
    rw [planarHistory_copyHistory_pieceTube φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C p J hi R]
    exact ⟨t, ht, rfl⟩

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

### `planarHistory_copyHistory_retainedTiles`

```lean
theorem planarHistory_copyHistory_retainedTiles (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (hL: 1 < L):
 let k
```

### `planarHistory_copyHistory_retainedTubes`

```lean
theorem planarHistory_copyHistory_retainedTubes (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (hL: 1 < L) (R: ℝ):
 let k
```

-/
