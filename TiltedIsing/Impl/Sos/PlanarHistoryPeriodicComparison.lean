-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCopySeries
public import TiltedIsing.Impl.Sos.PlanarHistoryLiteralBox

/-! # Actual periodic coefficients equal the literal planar history sums

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both contributing carriers
are exhaustively confined to the constructed common coordinate window.
The complete actual summand tests and physical Boltzmann weights agree.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicComparisonTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

namespace PlanarHistoryBoxCopyGeometry
variable {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}

/-- All three actual periodic source coefficients are the literal
intrinsic planar sums. Every test and both exhaustive restrictions are
proved, rather than assumed in the comparison. -/
theorem periodicParts_eq_literal (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (hL : 1 < historyLength β) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) B (Q.image (projectPeriodicTile n Θ₁ Θ₂)) =
      sosPlanarEnlargedCoefficientAt (planarHistory_reference φ hφ) β Q ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B (Q.image (projectPeriodicTile n Θ₁ Θ₂)) =
      sosPlanarEnlargedThinCoefficientAt (planarHistory_reference φ hφ) β Q ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B (Q.image (projectPeriodicTile n Θ₁ Θ₂)) =
      sosPlanarEnlargedFatCoefficientAt (planarHistory_reference φ hφ) β Q := by
  have hbox' : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, ∀ j : Fin 3,
      L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j := by
    intro q hq
    apply hbox q
    change q ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _) at hq
    rwa [planarHistory_periodicPatternFaces_coe] at hq
  have hs := planarHistory_periodicParts_eq_window B φ hφ Q hQ L U hbox' G.confinement_injective
  have hp := planarHistory_literalParts_eq_box (planarHistory_reference φ hφ) β hR Q L U hbox
  exact ⟨hs.1.trans ((G.reindex_full φ hφ β B hL hR Q hQ hbox center r hb hn).symm.trans hp.1.symm),
    hs.2.1.trans ((G.reindex_thin φ hφ β B hL hR Q hQ hbox center r hb hn).symm.trans hp.2.1.symm),
    hs.2.2.trans ((G.reindex_fat φ hφ β B hL hR Q hQ hbox center r hb hn).symm.trans hp.2.2.symm)⟩

end PlanarHistoryBoxCopyGeometry
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicComparison

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `periodicParts_eq_literal`

```lean
theorem periodicParts_eq_literal (G: PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (β : ℝ) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (hL: 1 < historyLength β) (hR: 2 ≤ historyRadius β)
 (Q: Finset (HexVertex × HexVertex)) (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hbox: ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (center: DiagonalPoint) (r: ℝ)
 (hb: ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
 (hn: 6 * (r + historyRadius β + 10) < (n: ℝ)):
 sosEnlargedCoefficients (φ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
