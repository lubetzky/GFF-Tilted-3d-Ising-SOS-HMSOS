-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCopyReindex

/-! # Reindexing the three actual source coefficient series

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. This is literal complete
history-series reindexing; all source tests have already been proved to
agree, including both thin and fat restrictions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryCopySeriesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable
namespace PlanarHistoryBoxCopyGeometry
variable {n Θ₁ Θ₂ : ℕ+} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

variable (β : ℝ) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (hL : 1 < historyLength β) (hR : 2 ≤ historyRadius β)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (center : DiagonalPoint) (r : ℝ)
    (hb : ∀ a ∈ Q, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ))

include G hL hR hQ hbox hb hn in
/-- Literal full history series are equal under the actual inverse
common-window carrier maps and their proved source tests. -/
theorem reindex_full :
    (∑' h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U),
      if h.1.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
    ∑' h : SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U : Set Cube),
      if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
        sosEnlargedCoefficientWeight β h.1 else 0 := by
  let e := G.historyEquiv φ hφ
  rw [← e.tsum_eq]
  apply tsum_congr
  intro h
  have he := G.historyEquiv_included φ hφ β B hL hR Q hQ hbox center r hb hn h
  by_cases hi : sosEnlargedSummandIncluded B (e h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))
  · have hp := he.mp hi
    simp only [hp, hi, if_pos]
    exact G.historyEquiv_weight φ hφ β h
  · have hp : ¬ h.1.summandIncluded β Q := fun hh => hi (he.mpr hh)
    simp only [hp, hi, false_and, if_neg, not_false_eq_true]

include G hL hR hQ hbox hb hn in
/-- Literal thin history series are equal under the actual inverse
common-window carrier maps and their proved source tests. -/
theorem reindex_thin :
    (∑' h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U),
      if h.1.summandIncluded β Q ∧ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
    ∑' h : SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U : Set Cube),
      if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ sosEnlargedSummandIsThin β h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
        sosEnlargedCoefficientWeight β h.1 else 0 := by
  let e := G.historyEquiv φ hφ
  rw [← e.tsum_eq]
  apply tsum_congr
  intro h
  have he := G.historyEquiv_included φ hφ β B hL hR Q hQ hbox center r hb hn h
  by_cases hi : sosEnlargedSummandIncluded B (e h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))
  · have hp := he.mp hi
    have ht := G.historyEquiv_thin φ hφ β B hL hR Q hQ hbox center r hb hn h hi
    simp only [hp, hi, true_and]
    rw [← ht]
    split_ifs <;> first | exact G.historyEquiv_weight φ hφ β h | rfl
  · have hp : ¬ h.1.summandIncluded β Q := fun hh => hi (he.mpr hh)
    simp only [hp, hi, false_and, if_neg, not_false_eq_true]

include G hL hR hQ hbox hb hn in
/-- Literal fat history series are equal under the actual inverse
common-window carrier maps and their proved source tests. -/
theorem reindex_fat :
    (∑' h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U),
      if h.1.summandIncluded β Q ∧ ¬ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
    ∑' h : SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U : Set Cube),
      if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ ¬ sosEnlargedSummandIsThin β h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
        sosEnlargedCoefficientWeight β h.1 else 0 := by
  let e := G.historyEquiv φ hφ
  rw [← e.tsum_eq]
  apply tsum_congr
  intro h
  have he := G.historyEquiv_included φ hφ β B hL hR Q hQ hbox center r hb hn h
  by_cases hi : sosEnlargedSummandIncluded B (e h).1 (Q.image (projectPeriodicTile n Θ₁ Θ₂))
  · have hp := he.mp hi
    have ht := G.historyEquiv_thin φ hφ β B hL hR Q hQ hbox center r hb hn h hi
    simp only [hp, hi, true_and]
    rw [← ht]
    split_ifs <;> first | exact G.historyEquiv_weight φ hφ β h | rfl
  · have hp : ¬ h.1.summandIncluded β Q := fun hh => hi (he.mpr hh)
    simp only [hp, hi, false_and, if_neg, not_false_eq_true]

end PlanarHistoryBoxCopyGeometry
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCopySeries

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `reindex_full`

```lean
theorem reindex_full:
 (∑' h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U),
 if h.1.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
 ∑' h: SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U: Set Cube),
 if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
 sosEnlargedCoefficientWeight β h.1 else 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `reindex_thin`

```lean
theorem reindex_thin:
 (∑' h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U),
 if h.1.summandIncluded β Q ∧ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
 ∑' h: SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U: Set Cube),
 if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ sosEnlargedSummandIsThin β h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
 sosEnlargedCoefficientWeight β h.1 else 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `reindex_fat`

```lean
theorem reindex_fat:
 (∑' h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U),
 if h.1.summandIncluded β Q ∧ ¬ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
 ∑' h: SosEmbeddedHistory φ hφ (planarHistory_boxWindow L U: Set Cube),
 if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ ¬ sosEnlargedSummandIsThin β h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
 sosEnlargedCoefficientWeight β h.1 else 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
