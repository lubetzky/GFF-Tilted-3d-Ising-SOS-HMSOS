-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes

/-! # Actual periodic high-excess mass and thin/fat tests

See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The source mass is allocated
to the matched actual base components. Embedded pattern tiles retain
the exact denominator of the source thin test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicMassTestsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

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

include G₀ G₁ hfaces hinj in
/-- The actual periodic high-excess footprint mass equals the literal
planar sum over all actual base components. -/
theorem planarHistory_copyHistory_highExcessMass (β : ℝ) :
    sosEnlargedHighExcessFootprintSize β (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 =
      h.highExcessMass hS β := by
  let g := planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj
  unfold sosEnlargedHighExcessFootprintSize SosLocalPlanarHistory.highExcessMass
  rw [← g.connectedComponentEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro C _
  rw [planarHistory_copyHistory_componentCard φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C,
    planarHistory_copyHistory_componentExcess φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj C]

include G₀ G₁ hfaces hinj in
/-- The actual source thin test is precisely the literal planar test on
an embedded pattern. Its complementary fat test therefore agrees as well. -/
theorem planarHistory_copyHistory_summandThin (β : ℝ)
    (Q : Finset (HexVertex × HexVertex))
    (hQ : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q : Set _)) :
    sosEnlargedSummandIsThin β (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ h.summandThin hS β Q := by
  unfold sosEnlargedSummandIsThin SosLocalPlanarHistory.summandThin
  rw [Finset.card_image_iff.mpr hQ, planarHistory_copyHistory_highExcessMass φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β]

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

### `planarHistory_copyHistory_highExcessMass`

```lean
theorem planarHistory_copyHistory_highExcessMass (β : ℝ):
 sosEnlargedHighExcessFootprintSize β (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 =
 h.highExcessMass hS β
```

### `planarHistory_copyHistory_summandThin`

```lean
theorem planarHistory_copyHistory_summandThin (β : ℝ)
 (Q: Finset (HexVertex × HexVertex))
 (hQ: Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q: Set _)):
 sosEnlargedSummandIsThin β (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ h.summandThin hS β Q
```

-/
