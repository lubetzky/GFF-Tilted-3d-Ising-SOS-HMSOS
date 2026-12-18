-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCopyTests

/-! # Literal intrinsic-to-periodic coefficient reindexing

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual two-stage
history equivalence preserves the source inclusion test, its thin/fat
classification and both full physical Boltzmann energies.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryCopyReindexTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

namespace PlanarHistoryBoxCopyGeometry
variable {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- Full intrinsic and actual periodic history carriers are inverse on
the constructed common coordinate confinement window. -/
def historyEquiv : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U) ≃
    SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U : Set Cube) :=
  planarHistory_periodicWindowEquiv φ hφ _ G.neighborWindow G.window_subset G.physical_injective
    G.neighbors G.sheets G.window_sheet G.star_sheet G.sheet_injective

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
/-- The full carrier equivalence preserves exactly the actual source
summand test, including the nonempty connected enlarged graph. -/
theorem historyEquiv_included (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U)) :
    sosEnlargedSummandIncluded B ((G.historyEquiv φ hφ) h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
      h.1.summandIncluded β Q := by
  have hh := G.included φ hφ β B hL hR Q hQ hbox center r hb hn
    (planarHistory_localize φ (planarHistory_boxWindow L U) hφ h)
  rw [planarHistory_forget_localize] at hh
  exact hh

include hL hR hQ hbox hb hn in
/-- The same intrinsic carrier equivalence preserves the actual thin/fat
classification on every actual contributing source history. -/
theorem historyEquiv_thin (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U))
    (hi : sosEnlargedSummandIncluded B ((G.historyEquiv φ hφ) h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))) :
    sosEnlargedSummandIsThin β ((G.historyEquiv φ hφ) h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
      h.1.summandThin β Q := by
  have hh := G.thin φ hφ β B hL hR Q hQ hbox center r hb hn
    (planarHistory_localize φ (planarHistory_boxWindow L U) hφ h) hi
  rw [planarHistory_forget_localize] at hh
  exact hh

/-- Every full intrinsic history has exactly its actual periodic source
Boltzmann weight under the common-window equivalence. -/
theorem historyEquiv_weight
    (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U)) :
    ENNReal.ofReal (Real.exp (-β * h.1.excess)) = sosEnlargedCoefficientWeight β ((G.historyEquiv φ hφ) h).1 := by
  unfold sosEnlargedCoefficientWeight
  rw [planarHistory_periodicWindowEquiv_excess φ hφ _ G.neighborWindow G.window_subset G.physical_injective
    G.neighbors G.sheets G.window_sheet G.star_sheet G.sheet_injective h]
  rfl

end PlanarHistoryBoxCopyGeometry
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCopyReindex

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `historyEquiv`

```lean
def historyEquiv: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U) ≃
 SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U: Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `historyEquiv_included`

```lean
theorem historyEquiv_included (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U)):
 sosEnlargedSummandIncluded B ((G.historyEquiv φ hφ) h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
 h.1.summandIncluded β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `historyEquiv_thin`

```lean
theorem historyEquiv_thin (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U))
 (hi: sosEnlargedSummandIncluded B ((G.historyEquiv φ hφ) h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))):
 sosEnlargedSummandIsThin β ((G.historyEquiv φ hφ) h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔
 h.1.summandThin β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `historyEquiv_weight`

```lean
theorem historyEquiv_weight
 (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U)):
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) = sosEnlargedCoefficientWeight β ((G.historyEquiv φ hφ) h).1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
