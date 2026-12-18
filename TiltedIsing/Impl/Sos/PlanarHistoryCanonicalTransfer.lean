-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalLiftChoice

/-! # Canonical SOS completion agrees with actual coefficients on the sector

§4.2 [`sec:sos-canonical`]. The canonical small
branch uses the literal planar coefficient and the proved comparison;
the large branch uses the actual fixed-period reference independence.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryCanonicalTransferTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Capping the cutoff preserves the actual comparison scale. -/
theorem sosSmallLocalityCutoff_le_comparison (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    sosSmallLocalityCutoff K hK ≤ Classical.choose (sosSmallLocality_periodicCoefficientAgreement K hK) :=
  min_le_left _ _

/-- The canonical cutoff retains an absolute one-sheet bound. -/
theorem sosSmallLocalityCutoff_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    sosSmallLocalityCutoff K hK ≤ 1/1000 := (min_le_right _ _).trans (min_le_left _ _)

/-- Every connected planar extension gives the same canonical small
coefficient triple; no reference or lift choice remains in its value. -/
theorem sosCanonicalCoefficients_small_eq (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (hn : 1000 ≤ (n : ℕ))
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hs : IsSmallSosCanonicalPattern K hK P) (E : SosCanonicalPlanarExtension P) :
    sosCanonicalCoefficients K hK B P = sosPlanarEnlargedParts β E.pattern := by
  have he : Nonempty (SosCanonicalPlanarExtension P) := ⟨E⟩
  rw [sosCanonicalCoefficients_small K hK B P hs he]
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hD : 0 ≤ sosSmallLocalityCutoff K hK * (n : ℝ) :=
    mul_nonneg (sosSmallLocalityCutoff_pos K hK).le hnpos.le
  have hupper := mul_le_mul_of_nonneg_right (sosSmallLocalityCutoff_le K hK) hnpos.le
  exact (Classical.choice he).coefficients_eq_of_embedded E β B.radiusLower
    (sosSmallLocalityCutoff K hK * (n : ℝ)) hD (by nlinarith) hs

/-- The canonical full, thin and fat coefficients agree with the actual
source history sums on every compatible containing reference. The 
size threshold is uniform in that reference, the pattern and its root. -/
theorem sosCanonicalCoefficients_eq_periodic (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        sosCanonicalCoefficients K hK B P =
          (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
            sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
            sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) := by
  obtain ⟨N, hN⟩ := (Classical.choose_spec (sosSmallLocality_periodicCoefficientAgreement K hK)).2 β
  refine ⟨max N 1000, ?_⟩
  intro n Θ₁ Θ₂ hn hslope B φ hφ P hP hc
  by_cases hs : IsSmallSosCanonicalPattern K hK P
  · have hdiam : HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
        (Classical.choose (sosSmallLocality_periodicCoefficientAgreement K hK) * (n : ℝ)) := by
      intro x hx y hy
      obtain ⟨a, b, ha, hb, hd⟩ := hs x hx y hy
      exact ⟨a, b, ha, hb, hd.trans (mul_le_mul_of_nonneg_right
        (sosSmallLocalityCutoff_le_comparison K hK) (by positivity))⟩
    obtain ⟨Q, hproj, hinj, heq⟩ := hN n Θ₁ Θ₂ ((le_max_left N 1000).trans hn) hslope B φ hφ P hP hc hdiam
    let E : SosCanonicalPlanarExtension P := ⟨Q, hproj, hinj⟩
    rw [sosCanonicalCoefficients_small_eq K hK ((le_max_right N 1000).trans hn) B P hs E]
    exact heq.symm
  · exact sosCanonicalCoefficients_large K hK B P hs ⟨φ, hφ, hP⟩ hc

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalTransfer

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosSmallLocalityCutoff_le_comparison`

```lean
theorem sosSmallLocalityCutoff_le_comparison (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 sosSmallLocalityCutoff K hK ≤ Classical.choose (sosSmallLocality_periodicCoefficientAgreement K hK)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosSmallLocalityCutoff_le`

```lean
theorem sosSmallLocalityCutoff_le (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 sosSmallLocalityCutoff K hK ≤ 1/1000
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_small_eq`

```lean
theorem sosCanonicalCoefficients_small_eq (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (hn: 1000 ≤ (n: ℕ))
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (hs: IsSmallSosCanonicalPattern K hK P) (E: SosCanonicalPlanarExtension P):
 sosCanonicalCoefficients K hK B P = sosPlanarEnlargedParts β E.pattern
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_eq_periodic`

```lean
theorem sosCanonicalCoefficients_eq_periodic (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (β : ℝ):
 ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 sosCanonicalCoefficients K hK B P =
 (sosEnlargedCoefficients (φ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
