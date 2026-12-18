-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCopyReindex
public import TiltedIsing.Impl.Sos.PlanarHistoryLiteralBox
public import TiltedIsing.Impl.Sos.PlanarHistoryContributingReference

/-! # Actual global contributing-history bijection

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Exhaustive confinement on both sides
removes all auxiliary window labels. Copying and lifting are inverse
on the literal complete contributing histories and preserve source tests.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryContributingPeriodicTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual periodic source-contributing histories, with no chosen window. -/
abbrev SosPeriodicContributingHistory {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :=
  {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosEnlargedSummandIncluded B h P}

/-- Exhaustive intrinsic confinement inserts only a proof of the common
coordinate window and does not change any complete history. -/
def planarHistory_contributingBoxEquiv (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex)) (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) :
    SosPlanarContributingHistory φ β Q ≃
      {h : SosConfinedPlanarHistory φ (planarHistory_boxWindow L U) // h.1.summandIncluded β Q} where
  toFun h := ⟨⟨h.1, planarHistory_literalHistory_box φ β hR Q L U hbox h.1 h.2⟩, h.2⟩
  invFun h := ⟨h.1.1, h.2⟩
  left_inv _ := rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

namespace PlanarHistoryBoxCopyGeometry
variable {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)

/-- Every actual source-contributing periodic history has the same fixed
window proof, derived from its own source test rather than supplied. -/
def periodicContributingBoxEquiv :
    SosPeriodicContributingHistory B φ hφ (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ≃
      {h : SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U : Set Cube) //
        sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))} where
  toFun h := ⟨⟨h.1, planarHistory_periodicHistory_localization B φ hφ Q hQ L U
    (fun q hq => hbox q (by
      change q ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _) at hq
      rwa [planarHistory_periodicPatternFaces_coe] at hq)) G.confinement_injective h.1 h.2⟩, h.2⟩
  invFun h := ⟨h.1.1, h.2⟩
  left_inv _ := rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

/-- Copying and lifting give actual inverse operations on the complete
source-contributing carriers, without window or realization counting labels. -/
def contributingEquiv (hL : 1 < historyLength β) (hR : 2 ≤ historyRadius β)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ)) :
    SosPlanarContributingHistory (planarHistory_reference φ hφ) β Q ≃
      SosPeriodicContributingHistory B φ hφ (Q.image (projectPeriodicTile n Θ₁ Θ₂)) :=
  (planarHistory_contributingBoxEquiv (planarHistory_reference φ hφ) β hR Q L U hbox).trans
    (((G.historyEquiv φ hφ).subtypeEquiv (fun h =>
      (G.historyEquiv_included φ hφ β B hL hR Q hQ hbox center r hb hn h).symm)).trans
      (G.periodicContributingBoxEquiv φ hφ β B Q hQ hbox).symm)

/-- The global contributing-history bijection preserves both physical
stage energies and the actual thin/fat label, after removing windows. -/
theorem contributingEquiv_data (hL : 1 < historyLength β) (hR : 2 ≤ historyRadius β)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (h : SosPlanarContributingHistory (planarHistory_reference φ hφ) β Q) :
    let k := (G.contributingEquiv φ hφ β B Q hQ hbox hL hR center r hb hn h).1
    h.1.excess1 = ((TiltedIsing.isingEnergy n k.intermediate : ℤ) - TiltedIsing.isingEnergy n φ.1 : ℝ) ∧
    h.1.excess2 = ((TiltedIsing.isingEnergy n k.finalSurface : ℤ) - TiltedIsing.isingEnergy n k.intermediate : ℝ) ∧
    (sosEnlargedSummandIsThin β k (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ↔ h.1.summandThin β Q) := by
  let a := (planarHistory_contributingBoxEquiv (planarHistory_reference φ hφ) β hR Q L U hbox h).1
  have he := planarHistory_periodicWindowEquiv_stageEnergy φ hφ _ G.neighborWindow G.window_subset
    G.physical_injective G.neighbors G.sheets G.window_sheet G.star_sheet G.sheet_injective a
  have hi := (G.contributingEquiv φ hφ β B Q hQ hbox hL hR center r hb hn h).2
  have ht := G.historyEquiv_thin φ hφ β B hL hR Q hQ hbox center r hb hn a hi
  exact ⟨he.1, he.2, ht⟩

end PlanarHistoryBoxCopyGeometry
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryContributingPeriodic

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `SosPeriodicContributingHistory`

```lean
abbrev SosPeriodicContributingHistory {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_contributingBoxEquiv`

```lean
def planarHistory_contributingBoxEquiv (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex)) (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j):
 SosPlanarContributingHistory φ β Q ≃
 {h: SosConfinedPlanarHistory φ (planarHistory_boxWindow L U) // h.1.summandIncluded β Q} where
 toFun h
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `periodicContributingBoxEquiv`

```lean
def periodicContributingBoxEquiv:
 SosPeriodicContributingHistory B φ hφ (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ≃
 {h: SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U: Set Cube) //
 sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))} where
 toFun h
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `contributingEquiv`

```lean
def contributingEquiv (hL: 1 < historyLength β) (hR: 2 ≤ historyRadius β)
 (center: DiagonalPoint) (r: ℝ)
 (hb: ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (hn: 6 * (r + historyRadius β + 10) < (n: ℝ)):
 SosPlanarContributingHistory (planarHistory_reference φ hφ) β Q ≃
 SosPeriodicContributingHistory B φ hφ (Q.image (projectPeriodicTile n Θ₁ Θ₂))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `contributingEquiv_data`

```lean
theorem contributingEquiv_data (hL: 1 < historyLength β) (hR: 2 ≤ historyRadius β)
 (center: DiagonalPoint) (r: ℝ)
 (hb: ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (hn: 6 * (r + historyRadius β + 10) < (n: ℝ))
 (h: SosPlanarContributingHistory (planarHistory_reference φ hφ) β Q):
 let k
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
