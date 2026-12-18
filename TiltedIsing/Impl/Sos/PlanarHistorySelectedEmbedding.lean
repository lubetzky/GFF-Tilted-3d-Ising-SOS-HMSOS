-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistorySelectedBounds

/-! # Injective actual selected-pattern tests from confined base footprints

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The source radius enlarges the common
centroid ball by a fixed additive margin. At the size threshold,
projection detects the full selected union and every enlarged overlap.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference} (h : SosFinitePlanarHistory φ)

/-- Full assigned-face containment implies literal component tile containment. -/
theorem componentTiles_subset_of_assigned (Q : Finset (HexVertex × HexVertex))
    (hP : ∀ d, h.assignedFootprint d ⊆
      {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q})
    (C : h.overlapGraph.ConnectedComponent) :
    (↑(h.componentTiles C) : Set (HexVertex × HexVertex)) ⊆ (Q : Set _) := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  have hqc := (h.componentFootprint_finite C).mem_toFinset.mp hq
  obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hqc
  exact (hP d hd).2

/-- The exact selected union and prescribed pattern embed in one common
ball. Hence actual quotient equality detects the full literal union. -/
theorem selectedUnion_projection_injective {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (hR : 0 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ φ.tiling)
    (hP : ∀ C, (↑(h.componentTiles C) : Set (HexVertex × HexVertex)) ⊆ (Q : Set _))
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ)) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
      ((⋃ C, h.selectedPattern β C) ∪ (Q : Set _)) := by
  have hh : ∀ e ∈ ((⋃ C, h.selectedPattern β C) ∪ (Q : Set _)),
      e ∈ φ.tiling ∧
        periodDistance true (triangleCenter e.1) center ≤ r + historyRadius β + 10 ∧
        periodDistance true (triangleCenter e.2) center ≤ r + historyRadius β + 10 := by
    intro e he
    rcases he with he | he
    · obtain ⟨C, he⟩ := Set.mem_iUnion.mp he
      exact h.selectedPattern_centroid_bounds β hR center r C
        (fun a ha => hb a (hP C ha)) e he
    · have hball := hb e he
      exact ⟨hQ he, by linarith [hball.1], by linarith [hball.2]⟩
  exact planarHistory_tileProjection_injOn_centroidBall φ _ (fun e he => (hh e he).1)
    center (r + historyRadius β + 10) hn (fun e he => (hh e he).2)

end SosFinitePlanarHistory
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySelectedEmbedding

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `componentTiles_subset_of_assigned`

```lean
theorem componentTiles_subset_of_assigned (Q: Finset (HexVertex × HexVertex))
 (hP: ∀ d, h.assignedFootprint d ⊆
 {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q})
 (C: h.overlapGraph.ConnectedComponent):
 (↑(h.componentTiles C): Set (HexVertex × HexVertex)) ⊆ (Q: Set _)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `selectedUnion_projection_injective`

```lean
theorem selectedUnion_projection_injective {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
 (hR: 0 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ φ.tiling)
 (hP: ∀ C, (↑(h.componentTiles C): Set (HexVertex × HexVertex)) ⊆ (Q: Set _))
 (center: DiagonalPoint) (r: ℝ)
 (hb: ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (hn: 6 * (r + historyRadius β + 10) < (n: ℝ)):
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
 ((⋃ C, h.selectedPattern β C) ∪ (Q: Set _))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
