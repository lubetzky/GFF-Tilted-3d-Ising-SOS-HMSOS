-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCopyGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryTwoStageBox

/-! # Literal planar sums in the quantitative source confinement box

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The precise fixed
coordinate window exhausts every contributing intrinsic history; window
proofs are never another summation label.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual quantitative box exhausts every complete contributing
intrinsic history, including all isolated outer and inner configurations. -/
theorem planarHistory_literalHistory_box (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (h : SosFinitePlanarHistory φ) (hi : h.summandIncluded β Q) :
    h.modificationWindow ⊆ planarHistory_boxWindow L U := by
  intro c hc
  apply (planarHistory_mem_cubeBox _ _ c).mpr
  exact h.modificationWindow_box _ (h.assignedFootprint_subset_of_summandIncluded β hR Q hi) L U hbox c hc

/-- Full, thin and fat literal planar sums use the same quantitative
coordinate window, chosen before every history. -/
theorem planarHistory_literalParts_eq_box (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) :
    sosPlanarEnlargedCoefficientAt φ β Q =
      (∑' h : SosConfinedPlanarHistory φ (planarHistory_boxWindow L U),
        if h.1.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
    sosPlanarEnlargedThinCoefficientAt φ β Q =
      (∑' h : SosConfinedPlanarHistory φ (planarHistory_boxWindow L U),
        if h.1.summandIncluded β Q ∧ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
    sosPlanarEnlargedFatCoefficientAt φ β Q =
      (∑' h : SosConfinedPlanarHistory φ (planarHistory_boxWindow L U),
        if h.1.summandIncluded β Q ∧ ¬ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) := by
  have hsup := planarHistory_literalHistory_box φ β hR Q L U hbox
  refine ⟨?_, ?_, ?_⟩
  · symm
    unfold sosPlanarEnlargedCoefficientAt SosConfinedPlanarHistory
    apply tsum_subtype_eq_of_support_subset
      (s := {h : SosFinitePlanarHistory φ | h.modificationWindow ⊆ planarHistory_boxWindow L U})
      (f := fun h : SosFinitePlanarHistory φ => if h.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
    intro h hn
    by_cases hi : h.summandIncluded β Q
    · exact hsup h hi
    · exact False.elim (hn (if_neg hi))
  · symm
    unfold sosPlanarEnlargedThinCoefficientAt SosConfinedPlanarHistory
    apply tsum_subtype_eq_of_support_subset
      (s := {h : SosFinitePlanarHistory φ | h.modificationWindow ⊆ planarHistory_boxWindow L U})
      (f := fun h : SosFinitePlanarHistory φ => if h.summandIncluded β Q ∧ h.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
    intro h hn
    by_cases hi : h.summandIncluded β Q
    · exact hsup h hi
    · exact False.elim (hn (if_neg (fun hh => hi hh.1)))
  · symm
    unfold sosPlanarEnlargedFatCoefficientAt SosConfinedPlanarHistory
    apply tsum_subtype_eq_of_support_subset
      (s := {h : SosFinitePlanarHistory φ | h.modificationWindow ⊆ planarHistory_boxWindow L U})
      (f := fun h : SosFinitePlanarHistory φ => if h.summandIncluded β Q ∧ ¬ h.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
    intro h hn
    by_cases hi : h.summandIncluded β Q
    · exact hsup h hi
    · exact False.elim (hn (if_neg (fun hh => hi hh.1)))

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryLiteralBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_literalHistory_box`

```lean
theorem planarHistory_literalHistory_box (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (h: SosFinitePlanarHistory φ) (hi: h.summandIncluded β Q):
 h.modificationWindow ⊆ planarHistory_boxWindow L U
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_literalParts_eq_box`

```lean
theorem planarHistory_literalParts_eq_box (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j):
 sosPlanarEnlargedCoefficientAt φ β Q =
 (∑' h: SosConfinedPlanarHistory φ (planarHistory_boxWindow L U),
 if h.1.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
 sosPlanarEnlargedThinCoefficientAt φ β Q =
 (∑' h: SosConfinedPlanarHistory φ (planarHistory_boxWindow L U),
 if h.1.summandIncluded β Q ∧ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
 sosPlanarEnlargedFatCoefficientAt φ β Q =
 (∑' h: SosConfinedPlanarHistory φ (planarHistory_boxWindow L U),
 if h.1.summandIncluded β Q ∧ ¬ h.1.summandThin β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
