-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCoefficient

/-! # Exhaustive window restriction without repeated counting

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Window restriction retains
the actual intrinsic history. Its proof of localization is not a new
decoration, and neither windows nor realizations are summed over.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual histories confined to a specified window. -/
abbrev SosConfinedPlanarHistory (φ : PlanarFootprintReference) (W : Finset Cube) :=
  {h : SosFinitePlanarHistory φ // h.modificationWindow ⊆ W}

/-- Exhaustive localization is a bijection on contributing decorated
histories. It preserves every field, not only its numerical weight. -/
def planarHistory_contributingWindowEquiv_of_confinement
    (φ : PlanarFootprintReference) (β : ℝ) (P : Finset (HexVertex × HexVertex))
    (W : Finset Cube) (hW : ∀ h : SosFinitePlanarHistory φ,
      h.summandIncluded β P → h.modificationWindow ⊆ W) :
    {h : SosFinitePlanarHistory φ // h.summandIncluded β P} ≃
      {h : SosConfinedPlanarHistory φ W // h.1.summandIncluded β P} where
  toFun h := ⟨⟨h.1, hW h.1 h.2⟩, h.2⟩
  invFun h := ⟨h.1.1, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A series supported on contributing histories can be restricted to an
exhaustive window without any summability assumption. -/
theorem planarHistory_sum_window_of_confinement
    (φ : PlanarFootprintReference) (β : ℝ) (P : Finset (HexVertex × HexVertex))
    (W : Finset Cube) (hW : ∀ h : SosFinitePlanarHistory φ,
      h.summandIncluded β P → h.modificationWindow ⊆ W)
    (f : SosFinitePlanarHistory φ → ENNReal)
    (hf : ∀ h, f h ≠ 0 → h.summandIncluded β P) :
    (∑' h : SosConfinedPlanarHistory φ W, f h.1) = ∑' h, f h := by
  exact tsum_subtype_eq_of_support_subset (fun h hh => hW h (hf h hh))

/-- A common window implements the full, thin and fat source sums at
once. The window is chosen from the pattern, before every summand. -/
theorem sosPlanarEnlargedCoefficientAt_window (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    ∃ W : Finset Cube,
      (∀ h : SosFinitePlanarHistory φ,
        h.summandIncluded β P → h.modificationWindow ⊆ W) ∧
      sosPlanarEnlargedCoefficientAt φ β P =
        (∑' h : SosConfinedPlanarHistory φ W,
          if h.1.summandIncluded β P then
            ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
      sosPlanarEnlargedThinCoefficientAt φ β P =
        (∑' h : SosConfinedPlanarHistory φ W,
          if h.1.summandIncluded β P ∧ h.1.summandThin β P then
            ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
      sosPlanarEnlargedFatCoefficientAt φ β P =
        (∑' h : SosConfinedPlanarHistory φ W,
          if h.1.summandIncluded β P ∧ ¬ h.1.summandThin β P then
            ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) := by
  obtain ⟨W, hW⟩ := SosFinitePlanarHistory.summand_confinement φ β hR P
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · apply (planarHistory_sum_window_of_confinement φ β P W hW _ ?_).symm
    intro h hn
    by_contra hi
    exact hn (if_neg hi)
  · apply (planarHistory_sum_window_of_confinement φ β P W hW _ ?_).symm
    intro h hn
    by_contra hi
    exact hn (if_neg (fun hh => hi hh.1))
  · apply (planarHistory_sum_window_of_confinement φ β P W hW _ ?_).symm
    intro h hn
    by_contra hi
    exact hn (if_neg (fun hh => hi hh.1))

end
end TiltedIsing.Impl.Sos
end

/-!
## Exhaustive window implementation 

```lean
def planarHistory_contributingWindowEquiv_of_confinement
 (φ : PlanarFootprintReference) (β : ℝ) (P: Finset (HexVertex × HexVertex))
 (W: Finset Cube) (hW: ∀ h: SosFinitePlanarHistory φ,
 h.summandIncluded β P → h.modificationWindow ⊆ W):
 {h: SosFinitePlanarHistory φ // h.summandIncluded β P} ≃
 {h: SosConfinedPlanarHistory φ W // h.1.summandIncluded β P}
```

```lean
theorem planarHistory_sum_window_of_confinement
 (φ : PlanarFootprintReference) (β : ℝ) (P: Finset (HexVertex × HexVertex))
 (W: Finset Cube) (hW: ∀ h: SosFinitePlanarHistory φ,
 h.summandIncluded β P → h.modificationWindow ⊆ W)
 (f: SosFinitePlanarHistory φ → ENNReal)
 (hf: ∀ h, f h ≠ 0 → h.summandIncluded β P):
 (∑' h: SosConfinedPlanarHistory φ W, f h.1) = ∑' h, f h
```

```lean
theorem sosPlanarEnlargedCoefficientAt_window (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (P: Finset (HexVertex × HexVertex)):
 ∃ W: Finset Cube,
 (∀ h: SosFinitePlanarHistory φ,
 h.summandIncluded β P → h.modificationWindow ⊆ W) ∧
 sosPlanarEnlargedCoefficientAt φ β P =
 (∑' h: SosConfinedPlanarHistory φ W,
 if h.1.summandIncluded β P then
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
 sosPlanarEnlargedThinCoefficientAt φ β P =
 (∑' h: SosConfinedPlanarHistory φ W,
 if h.1.summandIncluded β P ∧ h.1.summandThin β P then
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
 sosPlanarEnlargedFatCoefficientAt φ β P =
 (∑' h: SosConfinedPlanarHistory φ W,
 if h.1.summandIncluded β P ∧ ¬ h.1.summandThin β P then
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0)
```

* The two `_of_confinement` declarations are explicitly conditional
 helpers. Their exhaustive-window premise is discharged in
 `sosPlanarEnlargedCoefficientAt_window` by `summand_confinement`.
* Source regime: `historyRadius β ≥ 2` is the geometric source regime;
 `historyScales` supplies it for sufficiently large inverse temperature.
* Quantifiers: the one `W` precedes every contributing history and every
 full/thin/fat summand. No energy truncation is introduced.
* Decorated carrier: the equivalence keeps the actual history unchanged;
 in particular all defects, components, energies, decoded spin changes,
 slices, witnesses and thin/fat tests are identical under this restriction.
* Source sums: the three equalities are the literal sums at the explicit
 reference `φ`; the window is an implementation choice with no repeated
 counting. The generic supported-series equality also compares any two
 exhaustive windows by transitivity.
* This proves window independence at one reference. It does not assert
 reference-change independence, auxiliary realization independence,
 periodic agreement, or canonical completion.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosConfinedPlanarHistory`

```lean
abbrev SosConfinedPlanarHistory (φ : PlanarFootprintReference) (W : Finset Cube)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
