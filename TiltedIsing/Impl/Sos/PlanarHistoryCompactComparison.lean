-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistorySmallLocality

/-! # Compact-slope periodic coefficient agreement

The public source comparison for Lemma 4.13 [`lem:sos-small-locality`], with the standing
size quantifier. The finite connected
planar lift carries the literal reference-free bulk history coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryCompactComparisonTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A compact positive slope range has a positive simultaneous lower
bound on both physical slope coordinates. -/
theorem planarHistory_compactSlopes_bothLower (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p ∈ K, c ≤ p.1 ∧ c ≤ p.2 := by
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmin₁⟩ := hK.1.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q, hq, hmin₂⟩ := hK.1.exists_isMinOn hne continuous_snd.continuousOn
    let c := min 1 (min p.1 q.2)
    have hc : 0 < c := by
      dsimp [c]
      exact lt_min zero_lt_one (lt_min (hK.2 p hp).1 (hK.2 q hq).2)
    refine ⟨c, hc, min_le_left _ _, ?_⟩
    intro r hr
    constructor
    · exact ((min_le_right 1 (min p.1 q.2)).trans (min_le_left p.1 q.2)).trans (hmin₁ hr)
    · exact ((min_le_right 1 (min p.1 q.2)).trans (min_le_right p.1 q.2)).trans (hmin₂ hr)
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro p hp
    exact (hne ⟨p, hp⟩).elim

/-- `lem:sos-small-locality#periodic-coefficient-agreement` and
`eq:sos-small-locality`, Lemma 4.13 [`lem:sos-small-locality`]: the actual periodic full,
thin and fat coefficients equal the literal planar history coefficients
of the connected lift. places the size threshold after the uniform
smallness cutoff and fixed beta, before all periods and references. -/
theorem sosSmallLocality_periodicCoefficientAgreement (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      n₀ ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        HasFlatDiameter n Θ₁ Θ₂
          (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
        ∃ Q : SosPlanarHistoryPattern,
          Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles : Set _) ∧
          (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
            sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
            sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) = sosPlanarEnlargedParts β Q := by
  obtain ⟨c, hc, hc1, hlow⟩ := planarHistory_compactSlopes_bothLower K hK
  obtain ⟨η, hη, hηn⟩ := sosPlanarSmallLocality_periodicComparison c hc hc1
  refine ⟨η, hη, ?_⟩
  intro β
  obtain ⟨N, hN⟩ := hηn β
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hl := hlow _ hs
  exact hN n Θ₁ Θ₂ hn ((le_div_iff₀ hnpos).mp hl.1) ((le_div_iff₀ hnpos).mp hl.2)

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCompactComparison

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_compactSlopes_bothLower`

```lean
theorem planarHistory_compactSlopes_bothLower (K: Set (ℝ × ℝ))
 (hK: CompactPositiveSlopes K):
 ∃ c: ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p ∈ K, c ≤ p.1 ∧ c ≤ p.2
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosSmallLocality_periodicCoefficientAgreement`

```lean
theorem sosSmallLocality_periodicCoefficientAgreement (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
 n₀ ≤ (n: ℕ) → ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) (η * (n: ℝ)) →
 ∃ Q: SosPlanarHistoryPattern,
 Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles: Set _) ∧
 (sosEnlargedCoefficients (φ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/

/-!
Source statement, `lem:sos-small-locality#periodic-coefficient-agreement` and
`eq:sos-small-locality` (Lemma 4.13 [`lem:sos-small-locality`]), :
* Compact positive slopes: `K` and `hK: CompactPositiveSlopes K`.
* Uniform cutoff: `∃ η : ℝ, 0 < η`, before inverse temperature and periods.
* Fixed inverse temperature and standing large-size threshold:
 `∀ β : ℝ, ∃ n₀ : ℕ`, before `∀ n Θ₁ Θ₂`.
* Admissible physical torus in the slope range: positive periods, `n₀ ≤ n`,
 and the displayed slope-pair membership in `K`.
* Reference and scales: actual `B`, monotone `φ` and `hφ`.
* Connected contained small pattern: the subset, `Connected`, and
 `HasFlatDiameter ... (η*n)` premises on the whole closed covered region.
* Lift: `∃ Q: SosPlanarHistoryPattern`, projection image `= P` and `InjOn`.
* Coefficient conclusion: the actual full/thin/fat periodic triple equals
 `sosPlanarEnlargedParts β Q`, the literal reference-independent history sum.
* No test-equivalence or confinement premise occurs in this source declaration.
-/
