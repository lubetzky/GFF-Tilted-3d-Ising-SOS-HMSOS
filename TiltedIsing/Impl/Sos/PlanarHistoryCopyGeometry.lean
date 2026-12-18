-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCoordinateEmbedding

/-! # Constructed common-window copying geometry

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. This record contains only proof and window
data derived from the prescribed pattern box. It adds no labels to the
intrinsic or periodic history carriers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The fixed one-step window for both actual history stages. -/
def planarHistory_boxWindow (L U : Fin 3 → ℤ) : Finset Cube :=
  planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1)

/-- The exact copying chart for the fixed confinement window. -/
structure PlanarHistoryBoxCopyGeometry (n Θ₁ Θ₂ : ℕ+) (L U : Fin 3 → ℤ) where
  neighborWindow : Set Cube
  sheets : Fin 2 → Set Square
  window_subset : (planarHistory_boxWindow L U : Set Cube) ⊆ neighborWindow
  physical_injective : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) neighborWindow
  neighbors : ∀ j : Fin 3, ∀ c ∈ planarHistory_boxWindow L U,
    c + TiltedIsing.unitVec j ∈ neighborWindow ∧ c - TiltedIsing.unitVec j ∈ neighborWindow
  window_sheet : ∀ j : Fin 2, (planarHistory_boxWindow L U : Set Cube) ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' sheets j
  star_sheet : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' (planarHistory_boxWindow L U : Set Cube),
    ∀ y, SqStarAdj x y → y ∈ sheets j
  sheet_injective : ∀ j : Fin 2, Set.InjOn
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (sheets j)
  confinement_injective : ∀ j : Fin 2, Set.InjOn
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1))
    (nbhd2 (axisPlanePoint (j.castAdd 1) '' (planarHistory_boxWindow L U : Set Cube)))
  buffer_injective : ∀ i : Fin 3, Set.InjOn
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
    (axisPlanePoint i '' (planarHistory_cubeBox (fun j => (L j - 1) - 6)
      (fun j => (U j + 1) + 6) : Set Cube))

/-- The compact slope lower bound and a fixed width margin construct all
copying geometry before any actual history is chosen. -/
def planarHistory_boxCopyGeometry (n Θ₁ Θ₂ : ℕ+)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w + 14 < c * (n : ℝ)) :
    PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U := by
  have he := planarHistory_coordinate_embeddings n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U w hw hn
  have hlo : (fun j => L j - 1 - 1) = (fun j => L j - 2) := by funext j; ring
  have hhi : (fun j => U j + 1 + 1) = (fun j => U j + 2) := by funext j; ring
  refine {
    neighborWindow := (planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2) : Set Cube)
    sheets := fun i => nbhd2 (axisPlanePoint (i.castAdd 1) '' (planarHistory_boxWindow L U : Set Cube))
    window_subset := ?_
    physical_injective := he.1
    neighbors := ?_
    window_sheet := fun i => planarHistory_cubeBox_mem_sheet _ _ (i.castAdd 1)
    star_sheet := fun i => planarHistory_cubeBox_star_sheet _ _ (i.castAdd 1)
    sheet_injective := he.2.1
    confinement_injective := he.2.1
    buffer_injective := he.2.2 }
  · intro x hx
    change x ∈ planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2)
    simpa only [hlo, hhi] using planarHistory_cubeBox_subset_expanded
      (fun j => L j - 1) (fun j => U j + 1) hx
  · intro j x hx
    change x + TiltedIsing.unitVec j ∈ planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2) ∧
      x - TiltedIsing.unitVec j ∈ planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2)
    simpa only [hlo, hhi] using planarHistory_cubeBox_neighbors
      (fun j => L j - 1) (fun j => U j + 1) j x hx

/-- The constructed chart supplies the actual outer support record for
every history in the confinement window. -/
def PlanarHistoryBoxCopyGeometry.outer {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (h : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube)) :=
  planarHistory_localOuterEmbedding φ (fun j => L j - 1) (fun j => U j + 1) h (G.buffer_injective 0)

/-- The constructed chart supplies the actual intermediate-reference
inner support record for every history in the same window. -/
def PlanarHistoryBoxCopyGeometry.inner {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (h : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube)) :=
  planarHistory_localInnerEmbedding φ (fun j => L j - 1) (fun j => U j + 1) h (G.buffer_injective 1)

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCopyGeometry

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_boxWindow`

```lean
def planarHistory_boxWindow (L U: Fin 3 → ℤ): Finset Cube
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `PlanarHistoryBoxCopyGeometry`

```lean
structure PlanarHistoryBoxCopyGeometry (n Θ₁ Θ₂ : ℕ+) (L U: Fin 3 → ℤ)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_boxCopyGeometry`

```lean
def planarHistory_boxCopyGeometry (n Θ₁ Θ₂ : ℕ+)
 (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n: ℝ) ≤ Θ₁)
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w) (hn: w + 14 < c * (n: ℝ)):
 PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `PlanarHistoryBoxCopyGeometry.outer`

```lean
def PlanarHistoryBoxCopyGeometry.outer {n Θ₁ Θ₂ : ℕ+} {L U: Fin 3 → ℤ}
 (G: PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (h: SosLocalPlanarHistory φ (planarHistory_boxWindow L U: Set Cube))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `PlanarHistoryBoxCopyGeometry.inner`

```lean
def PlanarHistoryBoxCopyGeometry.inner {n Θ₁ Θ₂ : ℕ+} {L U: Fin 3 → ℤ}
 (G: PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (h: SosLocalPlanarHistory φ (planarHistory_boxWindow L U: Set Cube))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
