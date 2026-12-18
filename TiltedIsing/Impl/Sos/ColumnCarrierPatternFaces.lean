-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierPlanarBounds
public import TiltedIsing.Impl.Sos.PlanarHistoryBulkCoefficient

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The complete physical oriented-face mask of a finite pattern in its reference. -/
def sosColumnPatternFaces (φ : PlanarFootprintReference) (Q : Finset (HexVertex × HexVertex)) :
    Finset OrientedReferenceFace := (planarHistory_patternFaces_finite φ Q).toFinset

theorem sosColumnPatternFaces_coe (φ : PlanarFootprintReference) (Q : Finset (HexVertex × HexVertex)) :
    (sosColumnPatternFaces φ Q : Set _) =
      {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} :=
  Set.Finite.coe_toFinset _

theorem sosColumnPatternFaces_image (φ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ φ.tiling) :
    (sosColumnPatternFaces φ Q).image SosFinitePlanarHistory.faceTile = Q := by
  ext e
  constructor
  · rintro he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    have hq' : q ∈ (sosColumnPatternFaces φ Q : Set _) := hq
    rw [sosColumnPatternFaces_coe] at hq'
    exact hq'.2
  · intro he
    obtain ⟨p,hp⟩ := hQ he
    let q : OrientedReferenceFace := (p.1, true)
    have hq : q ∈ orientedReferenceFaces φ.spin := by
      refine ⟨?_,p.2.1⟩
      change φ.spin p.1.1 ≠ φ.spin (p.1.1 + TiltedIsing.unitVec p.1.2)
      rw [p.2.1,p.2.2]
      decide
    have ht : SosFinitePlanarHistory.faceTile q = e := hp
    refine Finset.mem_image.mpr ⟨q, ?_, ht⟩
    change q ∈ (sosColumnPatternFaces φ Q : Set _)
    rw [sosColumnPatternFaces_coe]
    exact ⟨hq, ht.symm ▸ he⟩

theorem sosColumnPatternFaces_card (φ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ φ.tiling) :
    (sosColumnPatternFaces φ Q).card = Q.card := by
  have hinj : Set.InjOn SosFinitePlanarHistory.faceTile (sosColumnPatternFaces φ Q : Set _) := by
    apply (planarHistory_faceTile_injective φ).mono
    intro q hq
    rw [sosColumnPatternFaces_coe] at hq
    exact hq.1
  calc
    _ = ((sosColumnPatternFaces φ Q).image SosFinitePlanarHistory.faceTile).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ = Q.card := congrArg Finset.card (sosColumnPatternFaces_image φ Q hQ)

/-- Intrinsic planar column confinement with the literal source enlarged-union test,
§6.4 [`sec:sos-physical-limit`]. No confinement ingredient is assumed. -/
theorem sosColumnCarrier_planarConfinement (φ : PlanarFootprintReference)
    (P : SosPlanarHistoryPattern) (hP : (P.tiles : Set _) ⊆ φ.tiling)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (h : SosFinitePlanarHistory φ) (hi : h.summandIncluded β P.tiles) :
    ∃ hA : (sosColumnPatternFaces φ P.tiles).Nonempty,
      let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hA
      let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hA
      (∀ c, (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
        ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
      (∀ z : Square,
        (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
        |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
          700 * P.tiles.card) := by
  let A := sosColumnPatternFaces φ P.tiles
  have himage := sosColumnPatternFaces_image φ P.tiles hP
  have hcard := sosColumnPatternFaces_card φ P.tiles hP
  have hne : A.Nonempty := by
    obtain ⟨v⟩ := P.connected.nonempty
    obtain ⟨e, he, _⟩ := Finset.mem_biUnion.mp v.2
    have hm : e ∈ A.image SosFinitePlanarHistory.faceTile := himage.symm ▸ he
    obtain ⟨q,hq,_⟩ := Finset.mem_image.mp hm
    exact ⟨q,hq⟩
  have hA : (A : Set _) ⊆ orientedReferenceFaces φ.spin := by
    rw [sosColumnPatternFaces_coe]
    exact fun _ hq => hq.1
  have hconn : (honeycomb.induce (triangleSupport (A.image SosFinitePlanarHistory.faceTile) : Set _)).Connected := by
    rw [himage]
    exact P.connected
  have hf : ∀ d, h.assignedFootprint d ⊆ (A : Set _) := by
    rw [sosColumnPatternFaces_coe]
    exact h.assignedFootprint_subset_of_summandIncluded β hR P.tiles hi
  refine ⟨hne, ?_⟩
  have hh := sosColumnCarrier_planar_of_footprints φ A hne hA hconn h hf
  dsimp only [A] at hh
  simpa only [hcard] using hh

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `sosColumnPatternFaces`

```lean
def sosColumnPatternFaces (φ : PlanarFootprintReference) (Q : Finset (HexVertex × HexVertex)) :
    Finset OrientedReferenceFace := (planarHistory_patternFaces_finite φ Q).toFinset

theorem sosColumnPatternFaces_coe (φ : PlanarFootprintReference) (Q : Finset (HexVertex × HexVertex)) :
    (sosColumnPatternFaces φ Q : Set _) =
      {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnPatternFaces_coe`

```lean
theorem sosColumnPatternFaces_coe (φ : PlanarFootprintReference) (Q : Finset (HexVertex × HexVertex)) :
    (sosColumnPatternFaces φ Q : Set _) =
      {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnPatternFaces_image`

```lean
theorem sosColumnPatternFaces_image (φ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ φ.tiling) :
    (sosColumnPatternFaces φ Q).image SosFinitePlanarHistory.faceTile = Q
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnPatternFaces_card`

```lean
theorem sosColumnPatternFaces_card (φ : PlanarFootprintReference)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ φ.tiling) :
    (sosColumnPatternFaces φ Q).card = Q.card
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnCarrier_planarConfinement`

```lean
theorem sosColumnCarrier_planarConfinement (φ : PlanarFootprintReference)
    (P : SosPlanarHistoryPattern) (hP : (P.tiles : Set _) ⊆ φ.tiling)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (h : SosFinitePlanarHistory φ) (hi : h.summandIncluded β P.tiles) :
    ∃ hA : (sosColumnPatternFaces φ P.tiles).Nonempty,
      let L := planarHistory_faceBoxLower (sosColumnPatternFaces φ P.tiles) hA
      let U := planarHistory_faceBoxUpper (sosColumnPatternFaces φ P.tiles) hA
      (∀ c, (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
        ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
      (∀ z : Square,
        (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
        |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
          700 * P.tiles.card)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.
-/
