-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryActualRealization
public import TiltedIsing.Impl.Sos.PlanarHistoryBulkCoefficient
public import TiltedIsing.Impl.Sos.MixedEnvelopesThinNode

/-! # Literal planar history envelopes from actual periodic realizations

See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; §4 [`sec:model-grassmann`]. The source numerical bounds
transfer through an actual history-sum identity on arbitrarily large
auxiliary tori, retaining the exact prescribed pattern cardinality.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryEnvelopesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The full, thin and fat literal planar coefficient envelopes hold on
every connected planar-extendable pattern, without an extension in any
prescribed physical sector or a supplied coefficient comparison. -/
theorem sosPlanarEnlargedParts_envelopes :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : SosPlanarHistoryPattern),
        (sosPlanarEnlargedParts β P).1 ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.tiles.card)) ∧
        (sosPlanarEnlargedParts β P).2.1 ≤
          ENNReal.ofReal (Real.exp (-(1/4:ℝ) * β^(2/5:ℝ) * P.tiles.card)) ∧
        (sosPlanarEnlargedParts β P).2.2 ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.tiles.card)) := by
  obtain ⟨C, β₁, hC, hfull⟩ := sosEnlargedCoefficient_uniformBudget
  obtain ⟨β₂, hthin⟩ := sosMixedEnvelopes_thinEnvelope_bound
  refine ⟨C, max β₁ β₂, hC, ?_⟩
  intro β hβ n Θ₁ Θ₂ B P
  let φ := Classical.choose P.extendable
  have hP : (P.tiles : Set _) ⊆ φ.tiling := Classical.choose_spec P.extendable
  obtain ⟨N₀, hN₀⟩ := planarHistory_literal_actualPeriodic_realization B φ P.tiles hP
  let N : ℕ+ := ⟨N₀+1, by omega⟩
  obtain ⟨ψ, hψ, S, hc, hf, ht, hfat⟩ := hN₀ N (by dsimp [N]; omega)
  change sosPlanarEnlargedCoefficientAt φ β P.tiles ≤ _ ∧
    sosPlanarEnlargedThinCoefficientAt φ β P.tiles ≤ _ ∧
    sosPlanarEnlargedFatCoefficientAt φ β P.tiles ≤ _
  have hb := hfull β ((le_max_left β₁ β₂).trans hβ) N N N ψ hψ S (P.tiles.image (projectPeriodicTile N N N))
  have ht' := hthin β ((le_max_right β₁ β₂).trans hβ) N N N ψ hψ S (P.tiles.image (projectPeriodicTile N N N))
  rw [← hf, ← ht, ← hfat]
  exact ⟨by simpa only [hc] using hb.1, by simpa only [hc] using ht', by simpa only [hc] using hb.2⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryEnvelopes

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosPlanarEnlargedParts_envelopes`

```lean
theorem sosPlanarEnlargedParts_envelopes:
 ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: SosPlanarHistoryPattern),
 (sosPlanarEnlargedParts β P).1 ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.tiles.card)) ∧
 (sosPlanarEnlargedParts β P).2.1 ≤
 ENNReal.ofReal (Real.exp (-(1/4:ℝ) * β^(2/5:ℝ) * P.tiles.card)) ∧
 (sosPlanarEnlargedParts β P).2.2 ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β/64) * P.tiles.card))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
