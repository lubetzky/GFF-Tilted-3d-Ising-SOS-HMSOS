-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCompactComparison
public import TiltedIsing.Impl.Sos.SmallLocalityReferenceIndependence

/-! # Canonical SOS coefficient completion on every torus pattern

Proposition 4.15 [`prop:interface-perturbed-positive-completion`], §4.2 [`sec:sos-canonical`]. Small patterns use
the literal reference-free planar enlarged history coefficients when
planar-extendable, large patterns use the actual periodic history sums
when extendable in the prescribed sector, and the other cases are zero.
All three parts use the same branch and auxiliary extension choice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance planarHistoryCanonicalTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A fixed positive lower bound on both coordinates of the compact slope range. -/
def sosCanonicalSlopeLower (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : ℝ :=
  Classical.choose (planarHistory_compactSlopes_bothLower K hK)

/-- The compact lower slope bound is positive and applies to every allowed sector. -/
theorem sosCanonicalSlopeLower_properties (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    0 < sosCanonicalSlopeLower K hK ∧ sosCanonicalSlopeLower K hK ≤ 1 ∧
      ∀ p ∈ K, sosCanonicalSlopeLower K hK ≤ p.1 ∧ sosCanonicalSlopeLower K hK ≤ p.2 :=
  Classical.choose_spec (planarHistory_compactSlopes_bothLower K hK)

/-- The actual positive smallness cutoff, capped to retain the
one-sheet geometry of all connected canonical lifts. -/
def sosSmallLocalityCutoff (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : ℝ :=
  min (Classical.choose (sosSmallLocality_periodicCoefficientAgreement K hK))
    (min (1/1000) (sosCanonicalSlopeLower K hK / 10000))

/-- The canonical cutoff is strictly positive before every beta or volume. -/
theorem sosSmallLocalityCutoff_pos (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    0 < sosSmallLocalityCutoff K hK :=
  lt_min (Classical.choose_spec (sosSmallLocality_periodicCoefficientAgreement K hK)).1
    (lt_min (by norm_num) (div_pos (sosCanonicalSlopeLower_properties K hK).1 (by norm_num)))

/-- The whole closed source lozenge region is small in the actual flat metric. -/
def IsSmallSosCanonicalPattern (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  HasFlatDiameter n Θ₁ Θ₂
    (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (sosSmallLocalityCutoff K hK * (n : ℝ))

/-- An actual connected planar-extendable physical lift. Its reference
is existential data of the pattern and never a coefficient counting label. -/
structure SosCanonicalPlanarExtension {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) where
  pattern : SosPlanarHistoryPattern
  projects : pattern.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P
  injective : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (pattern.tiles : Set _)

/-- An actual compatible periodic reference in the prescribed sector,
used only in the large-pattern branch of the source completion. -/
structure SosCanonicalTorusExtension {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) where
  reference : PeriodicTorusSurface n Θ₁ Θ₂
  monotone : IsMonotoneSurface reference.1
  in_reference : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage reference.1

/-- The actual full, thin and fat periodic history sums in one auxiliary
compatible containing reference, §4.2 [`sec:sos-canonical`]. -/
def SosCanonicalTorusExtension.coefficients {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : SosCanonicalTorusExtension P)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) : ENNReal × ENNReal × ENNReal :=
  (sosEnlargedCoefficients (φ := E.reference) (hφ := E.monotone) B P,
    sosEnlargedThinCoefficient (φ := E.reference) (hφ := E.monotone) B P,
    sosEnlargedFatCoefficient (φ := E.reference) (hφ := E.monotone) B P)

/-- Proposition 4.15 [`prop:interface-perturbed-positive-completion`], §4.2 [`sec:sos-canonical`]: the literal
canonical full/thin/fat rule on every torus pattern, including sectors
without an SOS interpretation. Planar extension does not require an
extension in the prescribed physical torus sector. -/
def sosCanonicalCoefficients (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal × ENNReal × ENNReal :=
  if IsSmallSosCanonicalPattern K hK P then
    if h : Nonempty (SosCanonicalPlanarExtension P) then
      sosPlanarEnlargedParts β (Classical.choice h).pattern
    else (0, 0, 0)
  else
    if h : Nonempty (SosCanonicalTorusExtension P) then
      (Classical.choice h).coefficients B
    else (0, 0, 0)

/-- The small branch uses exactly the literal planar enlarged history sums. -/
theorem sosCanonicalCoefficients_small (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : IsSmallSosCanonicalPattern K hK P)
    (he : Nonempty (SosCanonicalPlanarExtension P)) :
    sosCanonicalCoefficients K hK B P = sosPlanarEnlargedParts β (Classical.choice he).pattern := by
  simp only [sosCanonicalCoefficients, if_pos hs, dif_pos he]

/-- A small non-planar-extendable pattern has exactly the source zero value. -/
theorem sosCanonicalCoefficients_small_unextendable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : IsSmallSosCanonicalPattern K hK P)
    (he : ¬ Nonempty (SosCanonicalPlanarExtension P)) :
    sosCanonicalCoefficients K hK B P = (0, 0, 0) := by
  simp only [sosCanonicalCoefficients, if_pos hs, dif_neg he]

/-- The large branch equals the actual periodic coefficient in every
compatible reference, independently in all three parts. -/
theorem sosCanonicalCoefficients_large (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : ¬ IsSmallSosCanonicalPattern K hK P)
    (E : SosCanonicalTorusExtension P)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    sosCanonicalCoefficients K hK B P = E.coefficients B := by
  have he : Nonempty (SosCanonicalTorusExtension P) := ⟨E⟩
  simp only [sosCanonicalCoefficients, if_neg hs, dif_pos he]
  obtain ⟨hf, ht, hfat⟩ := sosSmallLocality_largePatternIndependence B
    (Classical.choice he).reference E.reference (Classical.choice he).monotone E.monotone P
    (Classical.choice he).in_reference E.in_reference hc
  exact Prod.ext hf (Prod.ext ht hfat)

/-- A large pattern absent from the prescribed torus sector receives zero. -/
theorem sosCanonicalCoefficients_large_unextendable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : ¬ IsSmallSosCanonicalPattern K hK P)
    (he : ¬ Nonempty (SosCanonicalTorusExtension P)) :
    sosCanonicalCoefficients K hK B P = (0, 0, 0) := by
  simp only [sosCanonicalCoefficients, if_neg hs, dif_neg he]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalCoefficients

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosCanonicalSlopeLower`

```lean
def sosCanonicalSlopeLower (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K): ℝ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalSlopeLower_properties`

```lean
theorem sosCanonicalSlopeLower_properties (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 0 < sosCanonicalSlopeLower K hK ∧ sosCanonicalSlopeLower K hK ≤ 1 ∧
 ∀ p ∈ K, sosCanonicalSlopeLower K hK ≤ p.1 ∧ sosCanonicalSlopeLower K hK ≤ p.2
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosSmallLocalityCutoff`

```lean
def sosSmallLocalityCutoff (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K): ℝ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosSmallLocalityCutoff_pos`

```lean
theorem sosSmallLocalityCutoff_pos (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 0 < sosSmallLocalityCutoff K hK
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `IsSmallSosCanonicalPattern`

```lean
def IsSmallSosCanonicalPattern (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂)): Prop
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalPlanarExtension`

```lean
structure SosCanonicalPlanarExtension {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalTorusExtension`

```lean
structure SosCanonicalTorusExtension {n Θ₁ Θ₂ : ℕ+} (P: Finset (PeriodicTile n Θ₁ Θ₂))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalTorusExtension.coefficients`

```lean
def SosCanonicalTorusExtension.coefficients {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 {P: Finset (PeriodicTile n Θ₁ Θ₂)} (E: SosCanonicalTorusExtension P)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β): ENNReal × ENNReal × ENNReal
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients`

```lean
def sosCanonicalCoefficients (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)): ENNReal × ENNReal × ENNReal
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_small`

```lean
theorem sosCanonicalCoefficients_small (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (hs: IsSmallSosCanonicalPattern K hK P)
 (he: Nonempty (SosCanonicalPlanarExtension P)):
 sosCanonicalCoefficients K hK B P = sosPlanarEnlargedParts β (Classical.choice he).pattern
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_small_unextendable`

```lean
theorem sosCanonicalCoefficients_small_unextendable (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (hs: IsSmallSosCanonicalPattern K hK P)
 (he: ¬ Nonempty (SosCanonicalPlanarExtension P)):
 sosCanonicalCoefficients K hK B P = (0, 0, 0)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_large`

```lean
theorem sosCanonicalCoefficients_large (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (hs: ¬ IsSmallSosCanonicalPattern K hK P)
 (E: SosCanonicalTorusExtension P)
 (hc: ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected):
 sosCanonicalCoefficients K hK B P = E.coefficients B
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_large_unextendable`

```lean
theorem sosCanonicalCoefficients_large_unextendable (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (hs: ¬ IsSmallSosCanonicalPattern K hK P)
 (he: ¬ Nonempty (SosCanonicalTorusExtension P)):
 sosCanonicalCoefficients K hK B P = (0, 0, 0)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/

/-!
Source statement, Proposition 4.15 [`prop:interface-perturbed-positive-completion`], :
* `K,hK` determine a single positive cutoff `sosSmallLocalityCutoff`,
 shrunk if necessary inside the cutoff. It does not depend on beta.
* `B` fixes the inverse temperature and actual physical period sector;
 `P` ranges over the whole finite pattern carrier.
* Smallness is the source flat diameter of the entire closed covered region.
* A small planar-extendable pattern is evaluated by the literal planar
 history triple of its connected lift; no physical-sector premise is added.
* A large physical-torus-extendable pattern is evaluated in a chosen actual
 containing monotone reference with precisely the prescribed periods.
* The remaining branches assign zero, exactly when the corresponding
 extension is absent; these branches are part of the source definition.
* `sosCanonicalCoefficients_small_eq` and the lift-choice equivalence prove
 independence of all small-branch choices. proves the large branch.
* Full, thin and fat parts use the same extension choice and the actual
 literal source tests; exact splitting is proved separately.
-/

/-!
## Canonical definition — complete branch rule

Verbatim definition for Proposition 4.15 [`prop:interface-perturbed-positive-completion`]:

```lean
def sosCanonicalCoefficients (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal × ENNReal × ENNReal :=
  if IsSmallSosCanonicalPattern K hK P then
    if h : Nonempty (SosCanonicalPlanarExtension P) then
      sosPlanarEnlargedParts β (Classical.choice h).pattern
    else (0, 0, 0)
  else
    if h : Nonempty (SosCanonicalTorusExtension P) then
      (Classical.choice h).coefficients B
    else (0, 0, 0)
```

* The first `if` is the source threshold on the entire closed pattern region.
* The first dependent `if` tests planar extension and uses its literal bulk
  coefficient triple; no physical-sector test occurs in that branch.
* The second dependent `if` tests extension in precisely the prescribed
  physical periodic sector and uses its actual periodic triple.
* Each `(0, 0, 0)` is exactly the corresponding absent-extension source branch.
* `K,hK` determine the uniform cutoff; `B` contains the source scales and beta.
* Both thin/fat parts share the displayed same reference choice as the full part.
-/
