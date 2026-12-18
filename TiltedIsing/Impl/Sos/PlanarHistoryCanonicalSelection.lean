-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSectorExtension
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalEnvelopes
public import TiltedIsing.Impl.Sos.SosMarkedInputPeriodicSelection

/-! # Canonical coefficient support and actual reference selection

§4.2 [`sec:sos-canonical`]. The canonical definition
is unchanged on auxiliary sectors. At the proved size threshold, its
connected nonzero parts are selected actual periodic coefficients because
small local data have a derived prescribed-sector realization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance planarHistoryCanonicalSelectionTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- An actual admissible reference exists at every positive prescribed
period triple, used as the harmless off-carrier reference selector value. -/
def sosCanonicalFallbackSurface (n Θ₁ Θ₂ : ℕ+) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨planarHistory_sectorSpin n Θ₁ Θ₂ 0 ∅ (fun _ => false), planarHistory_sectorSlab n Θ₁ Θ₂ 0,
    planarHistory_sectorSpin_admissible n Θ₁ Θ₂ 0 ∅ (fun _ => false) (by simp)⟩

/-- The fallback is an actual monotone reference, with ends supplied by
its constructed admissibility slab. -/
theorem sosCanonicalFallbackSurface_monotone (n Θ₁ Θ₂ : ℕ+) :
    IsMonotoneSurface (sosCanonicalFallbackSurface n Θ₁ Θ₂).1 := by
  have hm := planarHistory_antitone _ (planarHistory_sectorSpin_monotone n Θ₁ Θ₂ 0 ∅ (fun _ => false))
  have hi (i : Fin 3) : AntitoneIn i (sosCanonicalFallbackSurface n Θ₁ Θ₂).1 := by
    intro c
    apply hm
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.le_def]
  exact ⟨hi 0, hi 1, hi 2⟩

/-- Choose a compatible actual source reference for each extendable
pattern; this choice never labels a history or a counted pattern. -/
def sosCanonicalReferenceFor {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    PeriodicTorusSurface n Θ₁ Θ₂ :=
  if h : Nonempty (SosCanonicalTorusExtension P) then (Classical.choice h).reference
  else sosCanonicalFallbackSurface n Θ₁ Θ₂

/-- The selected source reference is always monotone. -/
theorem sosCanonicalReferenceFor_monotone {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    IsMonotoneSurface (sosCanonicalReferenceFor P).1 := by
  unfold sosCanonicalReferenceFor
  split_ifs with he
  · exact (Classical.choice he).monotone
  · exact sosCanonicalFallbackSurface_monotone n Θ₁ Θ₂

/-- The geometric reference selector used only by the finite marked
pattern-family implementation. -/
def sosCanonicalMarkedReferences {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    PeriodicFootprintReference n Θ₁ Θ₂ :=
  physicalFootprintReference (sosCanonicalReferenceFor P) (sosCanonicalReferenceFor_monotone P)

/-- Membership in the selected containing reference detects precisely
physical-sector extendability, and does not assert it as a source premise. -/
theorem sosCanonicalMarkedReferences_compatible_iff {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    ((P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (sosCanonicalMarkedReferences P).spin) ↔
      Nonempty (SosCanonicalTorusExtension P) := by
  constructor
  · intro hP
    exact ⟨⟨sosCanonicalReferenceFor P, sosCanonicalReferenceFor_monotone P, hP⟩⟩
  · intro he
    simpa only [sosCanonicalMarkedReferences, physicalFootprintReference, sosCanonicalReferenceFor, dif_pos he]
      using (Classical.choice he).in_reference

/-- The actual optional periodic coefficient selector, with the prescribed
zero branch when the original physical sector has no extension. -/
def sosCanonicalSelectedCoefficientReference {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β) :=
  if h : Nonempty (SosCanonicalTorusExtension P) then
    some ⟨(Classical.choice h).reference, (Classical.choice h).monotone, B⟩
  else none

/-- Canonical source parts equal the actual optional periodic selection
on the whole connected pattern carrier at the proved size threshold.
The small-branch realization and equality are discharged internally. -/
theorem sosCanonicalCoefficients_parts_eq_selected (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      (sosCanonicalCoefficients K hK B P).2 = sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P := by
  obtain ⟨N₁, hN₁⟩ := sosCanonicalPlanarExtension_sector_realization K hK
  obtain ⟨N₂, hN₂⟩ := sosCanonicalCoefficients_eq_periodic K hK β
  refine ⟨max N₁ N₂, ?_⟩
  intro n Θ₁ Θ₂ hn hs B P hc
  by_cases he : Nonempty (SosCanonicalTorusExtension P)
  · have hh := hN₂ n Θ₁ Θ₂ ((le_max_right N₁ N₂).trans hn) hs B
      (Classical.choice he).reference (Classical.choice he).monotone P (Classical.choice he).in_reference hc
    exact (congrArg Prod.snd hh).trans (by simp only [sosCanonicalSelectedCoefficientReference, dif_pos he, sosSelectedPeriodicParts])
  · have hh : sosCanonicalCoefficients K hK B P = (0,0,0) := by
      by_cases hsmall : IsSmallSosCanonicalPattern K hK P
      · have hnp : ¬ Nonempty (SosCanonicalPlanarExtension P) := fun hp =>
          he (hN₁ n Θ₁ Θ₂ ((le_max_left N₁ N₂).trans hn) hs P hsmall hp)
        exact sosCanonicalCoefficients_small_unextendable K hK B P hsmall hnp
      · exact sosCanonicalCoefficients_large_unextendable K hK B P hsmall he
    simp only [hh, sosCanonicalSelectedCoefficientReference, dif_neg he, sosSelectedPeriodicParts]

/-- The canonical full coefficient is exactly the sum of its two literal
history restrictions, in every canonical branch and on every sector. -/
theorem sosCanonicalCoefficients_eq_thin_add_fat (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (sosCanonicalCoefficients K hK B P).1 =
      (sosCanonicalCoefficients K hK B P).2.1 + (sosCanonicalCoefficients K hK B P).2.2 := by
  unfold sosCanonicalCoefficients
  split_ifs with hs he he
  · exact sosPlanarEnlargedCoefficientAt_eq_thin_add_fat _ _ _
  · simp
  · exact sosEnlargedCoefficient_eq_thin_add_fat B P
  · simp

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalSelection

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosCanonicalFallbackSurface`

```lean
def sosCanonicalFallbackSurface (n Θ₁ Θ₂ : ℕ+): PeriodicTorusSurface n Θ₁ Θ₂
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalFallbackSurface_monotone`

```lean
theorem sosCanonicalFallbackSurface_monotone (n Θ₁ Θ₂ : ℕ+):
 IsMonotoneSurface (sosCanonicalFallbackSurface n Θ₁ Θ₂).1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalReferenceFor`

```lean
def sosCanonicalReferenceFor {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 PeriodicTorusSurface n Θ₁ Θ₂
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalReferenceFor_monotone`

```lean
theorem sosCanonicalReferenceFor_monotone {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 IsMonotoneSurface (sosCanonicalReferenceFor P).1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalMarkedReferences`

```lean
def sosCanonicalMarkedReferences {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 PeriodicFootprintReference n Θ₁ Θ₂
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalMarkedReferences_compatible_iff`

```lean
theorem sosCanonicalMarkedReferences_compatible_iff {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 ((P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (sosCanonicalMarkedReferences P).spin) ↔
 Nonempty (SosCanonicalTorusExtension P)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalSelectedCoefficientReference`

```lean
def sosCanonicalSelectedCoefficientReference {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_parts_eq_selected`

```lean
theorem sosCanonicalCoefficients_parts_eq_selected (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K) (β : ℝ):
 ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 (sosCanonicalCoefficients K hK B P).2 = sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_eq_thin_add_fat`

```lean
theorem sosCanonicalCoefficients_eq_thin_add_fat (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 (sosCanonicalCoefficients K hK B P).1 =
 (sosCanonicalCoefficients K hK B P).2.1 + (sosCanonicalCoefficients K hK B P).2.2
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/

/-!
Source carrier/transfer statement:
* `sosCanonicalCoefficients_parts_eq_selected` quantifies `K,hK,β` before
  `∃ n₀`, then all admissible periods, scales and connected `P`.
* There is no containing-reference or physical extension hypothesis on `P`.
* The small branch obtains its prescribed-sector extension from the proved
  narrow-mask down-set construction. The absent-extension selector is zero.
* The conclusion is equality of both actual canonical ENNReal parts to the
  actual periodic selection; it is not an input estimate or a model activity.
* The full canonical coefficient equals the sum of its thin and fat parts
  on every branch and every sector, by `sosCanonicalCoefficients_eq_thin_add_fat`.
-/
