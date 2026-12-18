-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCopyGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryBoxTestEquivalence

/-! # Full actual source tests on the constructed common copying chart

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every per-history embedding premise of the
carrier comparison is now discharged from the prescribed pattern box.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryCopyTestsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every prescribed face base lies in the fixed confinement window. -/
theorem planarHistory_patternBox_mem_window (L U : Fin 3 → ℤ) (q : OrientedReferenceFace)
    (hb : ∀ j, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) :
    q.1.1 ∈ planarHistory_boxWindow L U := by
  apply (planarHistory_mem_cubeBox _ _ _).mpr
  intro j
  have hh := hb j
  omega

namespace PlanarHistoryBoxCopyGeometry
variable {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- The complete actual local-to-periodic history equivalence on the
constructed chart, including every full unordered stage family. -/
def localEquiv : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube) ≃
    SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U : Set Cube) :=
  sosSmallLocality_historyEquiv φ hφ _ G.neighborWindow (planarHistory_boxWindow L U).finite_toSet
    G.window_subset G.physical_injective G.neighbors G.sheets G.window_sheet G.star_sheet G.sheet_injective

variable (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (hL : 1 < historyLength β) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ))

include hL hR hQ hbox hb hn in
/-- Complete source and literal intrinsic inclusion tests agree, with
all per-history footprint and enlarged-union embeddings derived. -/
theorem included (h : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube)) :
    sosEnlargedSummandIncluded B ((G.localEquiv φ hφ) h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
    (planarHistory_forget φ (planarHistory_boxWindow L U) hφ h).summandIncluded β Q :=
  planarHistory_copyHistory_summandIncluded_on_box φ hφ _ G.neighborWindow G.window_subset
    G.physical_injective G.neighbors G.sheets G.window_sheet G.star_sheet G.sheet_injective h
    (G.outer φ h) (G.inner φ h) β B hL Q hQ L U hbox
    (fun q hq => planarHistory_patternBox_mem_window L U q (hbox q hq))
    (fun _ hx => hx) center r hb hn hR

include hL hR hQ hbox hb hn in
/-- The actual thin/fat test agrees on every contributing source history
under the same constructed inverse history map. -/
theorem thin (h : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube))
    (hi : sosEnlargedSummandIncluded B ((G.localEquiv φ hφ) h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂))) :
    sosEnlargedSummandIsThin β ((G.localEquiv φ hφ) h).1
      (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
    (planarHistory_forget φ (planarHistory_boxWindow L U) hφ h).summandThin β Q :=
  planarHistory_copyHistory_summandThin_on_box φ hφ _ G.neighborWindow G.window_subset
    G.physical_injective G.neighbors G.sheets G.window_sheet G.star_sheet G.sheet_injective h
    (G.outer φ h) (G.inner φ h) β B hL Q hQ L U hbox
    (fun q hq => planarHistory_patternBox_mem_window L U q (hbox q hq))
    (fun _ hx => hx) center r hb hn hR hi

end PlanarHistoryBoxCopyGeometry
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCopyTests

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_patternBox_mem_window`

```lean
theorem planarHistory_patternBox_mem_window (L U: Fin 3 → ℤ) (q: OrientedReferenceFace)
 (hb: ∀ j, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j):
 q.1.1 ∈ planarHistory_boxWindow L U
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `localEquiv`

```lean
def localEquiv: SosLocalPlanarHistory φ (planarHistory_boxWindow L U: Set Cube) ≃
 SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U: Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `included`

```lean
theorem included (h: SosLocalPlanarHistory φ (planarHistory_boxWindow L U: Set Cube)):
 sosEnlargedSummandIncluded B ((G.localEquiv φ hφ) h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
 (planarHistory_forget φ (planarHistory_boxWindow L U) hφ h).summandIncluded β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `thin`

```lean
theorem thin (h: SosLocalPlanarHistory φ (planarHistory_boxWindow L U: Set Cube))
 (hi: sosEnlargedSummandIncluded B ((G.localEquiv φ hφ) h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂))):
 sosEnlargedSummandIsThin β ((G.localEquiv φ hφ) h).1
 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
 (planarHistory_forget φ (planarHistory_boxWindow L U) hφ h).summandThin β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
