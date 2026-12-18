-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationEnlargement

/-! # Actual source test and coefficient translation covariance

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Physical
translation is a bijection of complete finite histories preserving both
energies, exact selected unions, enlarged connectedness and thin/fat labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {φ : PlanarFootprintReference}

/-- The enlarged overlap graphs are isomorphic under actual translation. -/
def planarHistory_translate_enlargedGraphIso (v : Cube) (h : SosFinitePlanarHistory φ) (β : ℝ) :
    h.enlargedGraph β ≃g (h.shift v).enlargedGraph β where
  toEquiv := (planarHistory_shift_graphIso v h).connectedComponentEquiv
  map_rel_iff' := by
    intro C D
    change ((planarHistory_shift_graphIso v h).connectedComponentEquiv C ≠
      (planarHistory_shift_graphIso v h).connectedComponentEquiv D ∧
      ((h.shift v).selectedPattern β ((planarHistory_shift_graphIso v h).connectedComponentEquiv C) ∩
       (h.shift v).selectedPattern β ((planarHistory_shift_graphIso v h).connectedComponentEquiv D)).Nonempty) ↔
      (C ≠ D ∧ (h.selectedPattern β C ∩ h.selectedPattern β D).Nonempty)
    rw [((planarHistory_shift_graphIso v h).connectedComponentEquiv).injective.ne_iff,
      planarHistory_translate_selectedPattern, planarHistory_translate_selectedPattern,
      ← Set.image_inter (planarHistory_tileShift v).injective, Set.image_nonempty]

/-- The exact source inclusion test commutes with physical translation. -/
theorem planarHistory_translate_summandIncluded (v : Cube) (h : SosFinitePlanarHistory φ)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    (h.shift v).summandIncluded β (Q.image (planarHistory_tileShift v)) ↔ h.summandIncluded β Q := by
  let e := (planarHistory_shift_graphIso v h).connectedComponentEquiv
  unfold SosFinitePlanarHistory.summandIncluded
  rw [← (planarHistory_translate_enlargedGraphIso v h β).connected_iff, ← e.surjective.iUnion_comp]
  simp only [e, planarHistory_translate_selectedPattern, Finset.coe_image]
  rw [← Set.image_iUnion, (Set.image_injective.mpr (planarHistory_tileShift v).injective).eq_iff]
  exact and_congr_left (fun _ => e.nonempty_congr.symm)

/-- The actual thin/fat threshold is preserved with the same pattern size. -/
theorem planarHistory_translate_summandThin (v : Cube) (h : SosFinitePlanarHistory φ)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    (h.shift v).summandThin β (Q.image (planarHistory_tileShift v)) ↔ h.summandThin β Q := by
  unfold SosFinitePlanarHistory.summandThin
  rw [planarHistory_translate_highExcessMass, planarHistory_tileShift_card]

/-- All three literal bulk history sums are translation covariant. -/
theorem sosPlanarEnlargedParts_translation (v : Cube) (φ : PlanarFootprintReference)
    (β : ℝ) (Q : Finset (HexVertex × HexVertex)) :
    sosPlanarEnlargedCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
      sosPlanarEnlargedCoefficientAt φ β Q ∧
    sosPlanarEnlargedThinCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
      sosPlanarEnlargedThinCoefficientAt φ β Q ∧
    sosPlanarEnlargedFatCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
      sosPlanarEnlargedFatCoefficientAt φ β Q := by
  let e := planarHistory_translationEquiv v φ
  have hI (h : SosFinitePlanarHistory φ) :
      (e h).summandIncluded β (Q.image (planarHistory_tileShift v)) ↔ h.summandIncluded β Q :=
    planarHistory_translate_summandIncluded v h β Q
  have hT (h : SosFinitePlanarHistory φ) :
      (e h).summandThin β (Q.image (planarHistory_tileShift v)) ↔ h.summandThin β Q :=
    planarHistory_translate_summandThin v h β Q
  have hE (h : SosFinitePlanarHistory φ) : (e h).excess = h.excess := (h.shift_excess v).2.2
  unfold sosPlanarEnlargedCoefficientAt sosPlanarEnlargedThinCoefficientAt sosPlanarEnlargedFatCoefficientAt
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [← e.tsum_eq]
    apply tsum_congr
    intro h
    simp only [hI, hT, hE]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryTranslationTests

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_translate_enlargedGraphIso`

```lean
def planarHistory_translate_enlargedGraphIso (v: Cube) (h: SosFinitePlanarHistory φ) (β : ℝ):
 h.enlargedGraph β ≃g (h.shift v).enlargedGraph β where
 toEquiv
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_summandIncluded`

```lean
theorem planarHistory_translate_summandIncluded (v: Cube) (h: SosFinitePlanarHistory φ)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 (h.shift v).summandIncluded β (Q.image (planarHistory_tileShift v)) ↔ h.summandIncluded β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_translate_summandThin`

```lean
theorem planarHistory_translate_summandThin (v: Cube) (h: SosFinitePlanarHistory φ)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 (h.shift v).summandThin β (Q.image (planarHistory_tileShift v)) ↔ h.summandThin β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosPlanarEnlargedParts_translation`

```lean
theorem sosPlanarEnlargedParts_translation (v: Cube) (φ : PlanarFootprintReference)
 (β : ℝ) (Q: Finset (HexVertex × HexVertex)):
 sosPlanarEnlargedCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
 sosPlanarEnlargedCoefficientAt φ β Q ∧
 sosPlanarEnlargedThinCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
 sosPlanarEnlargedThinCoefficientAt φ β Q ∧
 sosPlanarEnlargedFatCoefficientAt (planarHistory_referenceShift v φ) β (Q.image (planarHistory_tileShift v)) =
 sosPlanarEnlargedFatCoefficientAt φ β Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
