-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicEnlargement
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicMassTests

/-! # Complete source history summand tests on an embedded planar carrier

See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Actual selected
patterns determine the enlarged source graph and its exact union test.
The finite geometry assumptions here are construction inputs to be
obtained from the uniform smallness, not additional source hypotheses.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicSummandTestsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- An embedding of the two full carriers detects equality of their images. -/
theorem planarHistory_image_eq_iff_of_union_injective {X Y : Type*} (f : X → Y)
    (A B : Set X) (hinj : Set.InjOn f (A ∪ B)) : f '' A = f '' B ↔ A = B := by
  constructor
  · intro he
    ext x
    constructor
    · intro hx
      have hm : f x ∈ f '' B := by rw [← he]; exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hey⟩ := hm
      exact hinj (Or.inr hy) (Or.inl hx) hey ▸ hy
    · intro hx
      have hm : f x ∈ f '' A := by rw [he]; exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hey⟩ := hm
      exact hinj (Or.inl hy) (Or.inr hx) hey ▸ hy
  · rintro rfl; rfl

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

    (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL : 1 < historyLength β)

/-- The complete source enlarged overlap graph agrees with the actual
planar selected-pattern overlap graph when their full union embeds. -/
def planarHistory_copyHistory_enlargedGraphIso
    (hsel : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (⋃ C, h.selectedPattern hS β C)) :
    h.enlargedGraph hS β ≃g sosEnlargedOverlapGraph B
      (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 where
  toEquiv := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv
  map_rel_iff' := by
    let e := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv
    intro C D
    simp only [sosEnlargedOverlapGraph, SosLocalPlanarHistory.enlargedGraph,
      ← Finset.coe_nonempty, Finset.coe_inter]
    change (e C ≠ e D ∧ ((↑(sosEnlargedComponentPattern B _ (e C)) : Set (PeriodicTile n Θ₁ Θ₂)) ∩
      (↑(sosEnlargedComponentPattern B _ (e D)) : Set (PeriodicTile n Θ₁ Θ₂))).Nonempty) ↔
      (C ≠ D ∧ (h.selectedPattern hS β C ∩ h.selectedPattern hS β D).Nonempty)
    rw [e.injective.ne_iff,
      planarHistory_copyHistory_selectedPattern φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β B hL C,
      planarHistory_copyHistory_selectedPattern φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β B hL D]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t, ⟨x, hx, hext⟩, ⟨y, hy, heyt⟩⟩
      have he := hsel (Set.mem_iUnion.mpr ⟨C, hx⟩) (Set.mem_iUnion.mpr ⟨D, hy⟩)
        (hext.trans heyt.symm)
      exact ⟨x, hx, he.symm ▸ hy⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨_, ⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩

include G₀ G₁ hfaces hinj hL in
/-- The full source selected-pattern union is the projected planar union. -/
theorem planarHistory_copyHistory_selectedUnion :
    sosEnlargedHistoryUnion B (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 =
      projectPeriodicTile n Θ₁ Θ₂ '' (⋃ C, h.selectedPattern hS β C) := by
  let e := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv
  unfold sosEnlargedHistoryUnion
  rw [← e.surjective.iUnion_comp]
  simp only [e, planarHistory_copyHistory_selectedPattern φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β B hL,
    Set.image_iUnion]

include G₀ G₁ hfaces hinj hL in
/-- Every exact source coefficient summand test agrees on the embedded
carrier: nonemptiness, enlarged connectedness and the full prescribed union. -/
theorem planarHistory_copyHistory_summandIncluded (Q : Finset (HexVertex × HexVertex))
    (hsel : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
      ((⋃ C, h.selectedPattern hS β C) ∪ (Q : Set _))) :
    sosEnlargedSummandIncluded B (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ h.summandIncluded hS β Q := by
  let e := (planarHistory_copyHistory_graphIso_of_embedding φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj).connectedComponentEquiv
  have gi := planarHistory_copyHistory_enlargedGraphIso φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β B hL (hsel.mono Set.subset_union_left)
  unfold sosEnlargedSummandIncluded SosEnlargedGraphConnected SosLocalPlanarHistory.summandIncluded
  rw [← e.nonempty_congr, ← gi.connected_iff,
    planarHistory_copyHistory_selectedUnion φ hφ S T hS hST hT hnb V hSV hstar hV h G₀ G₁ hfaces hinj β B hL, Finset.coe_image,
    planarHistory_image_eq_iff_of_union_injective _ _ _ hsel]
  exact and_assoc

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

### `planarHistory_image_eq_iff_of_union_injective`

```lean
theorem planarHistory_image_eq_iff_of_union_injective {X Y: Type*} (f: X → Y)
 (A B: Set X) (hinj: Set.InjOn f (A ∪ B)): f '' A = f '' B ↔ A = B
```

### `planarHistory_copyHistory_enlargedGraphIso`

```lean
def planarHistory_copyHistory_enlargedGraphIso
 (hsel: Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (⋃ C, h.selectedPattern hS β C)):
 h.enlargedGraph hS β ≃g sosEnlargedOverlapGraph B
 (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
```

### `planarHistory_copyHistory_selectedUnion`

```lean
theorem planarHistory_copyHistory_selectedUnion:
 sosEnlargedHistoryUnion B (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1 =
 projectPeriodicTile n Θ₁ Θ₂ '' (⋃ C, h.selectedPattern hS β C)
```

### `planarHistory_copyHistory_summandIncluded`

```lean
theorem planarHistory_copyHistory_summandIncluded (Q: Finset (HexVertex × HexVertex))
 (hsel: Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
 ((⋃ C, h.selectedPattern hS β C) ∪ (Q: Set _))):
 sosEnlargedSummandIncluded B (sosSmallLocality_copyHistory φ hφ S T hS hST hT hnb V hSV hstar hV h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ h.summandIncluded hS β Q
```

-/
