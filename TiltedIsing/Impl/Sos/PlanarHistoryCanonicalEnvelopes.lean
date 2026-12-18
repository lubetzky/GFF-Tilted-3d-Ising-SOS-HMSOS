-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalTransfer
public import TiltedIsing.Impl.Sos.PlanarHistoryEnvelopes

/-! # Canonical SOS numerical envelopes on every torus sector

§4.2 [`sec:sos-canonical`]. The small branch uses the
proved literal planar envelopes even outside the physical sector. The
large branch uses the actual periodic envelopes; the remaining branches
are precisely the source zero cases.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance planarHistoryCanonicalEnvelopesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual connected planar extensions retain the exact source tile count. -/
theorem SosCanonicalPlanarExtension.card {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E : SosCanonicalPlanarExtension P) : E.pattern.tiles.card = P.card := by
  calc
    E.pattern.tiles.card = (E.pattern.tiles.image (projectPeriodicTile n Θ₁ Θ₂)).card :=
      (Finset.card_image_iff.mpr E.injective).symm
    _ = P.card := congrArg Finset.card E.projects

/-- The full, thin and fat canonical coefficients obey the source numerical
envelopes on every torus pattern. No physical-sector extendability is
assumed of the canonical small-pattern branch. -/
theorem sosCanonicalCoefficients_envelopes :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
        (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (sosCanonicalCoefficients K hK B P).1 ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card)) ∧
        (sosCanonicalCoefficients K hK B P).2.1 ≤
          ENNReal.ofReal (Real.exp (-(1/4:ℝ) * β^(2/5:ℝ) * P.card)) ∧
        (sosCanonicalCoefficients K hK B P).2.2 ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card)) := by
  obtain ⟨C₁, β₁, hC₁, hp⟩ := sosPlanarEnlargedParts_envelopes
  obtain ⟨C₂, β₂, hC₂, ht⟩ := sosEnlargedCoefficient_uniformBudget
  obtain ⟨β₃, hthin⟩ := sosMixedEnvelopes_thinEnvelope_bound
  refine ⟨max C₁ C₂, max β₁ (max β₂ β₃), hC₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ K hK n Θ₁ Θ₂ B P
  have hβ₁ := (le_max_left β₁ (max β₂ β₃)).trans hβ
  have hβ₂ := (le_max_left β₂ β₃).trans ((le_max_right β₁ (max β₂ β₃)).trans hβ)
  have hβ₃ := (le_max_right β₂ β₃).trans ((le_max_right β₁ (max β₂ β₃)).trans hβ)
  have hmono (C : ℝ) (hC : C ≤ max C₁ C₂) :
      ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card)) ≤
      ENNReal.ofReal (Real.exp (max C₁ C₂ * Real.exp (-β/64) * P.card)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)) (Nat.cast_nonneg _)
  unfold sosCanonicalCoefficients
  split_ifs with hs he he
  · let E := Classical.choice he
    have hb := hp β hβ₁ n Θ₁ Θ₂ B E.pattern
    rw [E.card] at hb
    exact ⟨hb.1.trans (hmono C₁ (le_max_left _ _)), hb.2.1, hb.2.2.trans (hmono C₁ (le_max_left _ _))⟩
  · exact ⟨bot_le, bot_le, bot_le⟩
  · let E := Classical.choice he
    have hb := ht β hβ₂ n Θ₁ Θ₂ E.reference E.monotone B P
    have htb := hthin β hβ₃ n Θ₁ Θ₂ E.reference E.monotone B P
    exact ⟨hb.1.trans (hmono C₂ (le_max_right _ _)), htb, hb.2.trans (hmono C₂ (le_max_right _ _))⟩
  · exact ⟨bot_le, bot_le, bot_le⟩

/-- Converting the canonical parts to nonnegative reals retains the exact
ENNReal history sums on the whole carrier, with no infinite-value truncation. -/
theorem sosCanonicalCoefficients_recovery :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      (((sosCanonicalCoefficients K hK B P).2.1).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
      (((sosCanonicalCoefficients K hK B P).2.2).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.2 := by
  obtain ⟨C, β₀, _, hb⟩ := sosCanonicalCoefficients_envelopes
  filter_upwards [Filter.eventually_ge_atTop β₀] with β hβ
  intro K hK n Θ₁ Θ₂ B P
  have hh := hb β hβ K hK n Θ₁ Θ₂ B P
  exact ⟨ENNReal.coe_toNNReal (ne_of_lt (lt_of_le_of_lt hh.2.1 ENNReal.ofReal_lt_top)),
    ENNReal.coe_toNNReal (ne_of_lt (lt_of_le_of_lt hh.2.2 ENNReal.ofReal_lt_top))⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalEnvelopes

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `SosCanonicalPlanarExtension.card`

```lean
theorem SosCanonicalPlanarExtension.card {n Θ₁ Θ₂ : ℕ+} {P: Finset (PeriodicTile n Θ₁ Θ₂)}
 (E: SosCanonicalPlanarExtension P): E.pattern.tiles.card = P.card
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_envelopes`

```lean
theorem sosCanonicalCoefficients_envelopes:
 ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (sosCanonicalCoefficients K hK B P).1 ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card)) ∧
 (sosCanonicalCoefficients K hK B P).2.1 ≤
 ENNReal.ofReal (Real.exp (-(1/4:ℝ) * β^(2/5:ℝ) * P.card)) ∧
 (sosCanonicalCoefficients K hK B P).2.2 ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.card))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalCoefficients_recovery`

```lean
theorem sosCanonicalCoefficients_recovery:
 ∀ᶠ β : ℝ in Filter.atTop, ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (((sosCanonicalCoefficients K hK B P).2.1).toNNReal: ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
 (((sosCanonicalCoefficients K hK B P).2.2).toNNReal: ENNReal) = (sosCanonicalCoefficients K hK B P).2.2
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
