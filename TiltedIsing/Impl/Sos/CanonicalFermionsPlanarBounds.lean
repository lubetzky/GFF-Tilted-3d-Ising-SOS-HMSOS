-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsRGCarriers

/-! # Planar SOS labelled field bounds
§4.2 [`sec:sos-canonical`]. The actual physical edge products are included, and
all internal histories have already been summed in the coefficients. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section

/-- A normalized liquid edge product cannot enlarge a summed physical
coefficient, uniformly over all unit-modulus twists. -/
theorem sosRGPlanarLabelledScalar_zero_norm_le (β : ℝ) (P : RGPlanarPattern) (a : ENNReal)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1) :
    ‖sosRGPlanarLabelledScalar β P a w y 0‖ ≤ a.toReal := by
  unfold sosRGPlanarLabelledScalar
  simp only [Pi.zero_apply, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, norm_prod]
  apply mul_le_of_le_one_right ENNReal.toReal_nonneg
  apply Finset.prod_le_one₀
  · intro e he
    exact norm_nonneg _
  · intro e he
    exact rgPlanarBerezinEdgeCoefficient_norm_le_one w y hy e.1

/-- Thin/fat labelled coefficient bounds in the exact `2|P|` field-count
convention. The torus correction is absent on the literal planar family. -/
theorem sosCanonicalPlanarLabelledBounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : SosPlanarHistoryPattern) (w : LiquidHoneycombWeights)
        (y : Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
        ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.1 w y 0‖ ≤
          Real.exp ((-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.tiles.card:ℕ):ℝ)) ∧
        ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.2 w y 0‖ ≤
          Real.exp ((C*Real.exp (-β/64)/2)*((2*P.tiles.card:ℕ):ℝ)) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosPlanarEnlargedParts_envelopes
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  intro n Θ₁ Θ₂ B P w y hy
  have henv := hb β hβ n Θ₁ Θ₂ B P
  have hbound (a : ENNReal) (t : ℝ) (ha : a ≤ ENNReal.ofReal t) (ht : 0 ≤ t) :
      ‖sosRGPlanarLabelledScalar β P.toRG a w y 0‖ ≤ t := by
    apply (sosRGPlanarLabelledScalar_zero_norm_le β P.toRG a w y hy).trans
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq (ENNReal.toReal_ofReal ht)
  have ht := hbound _ _ henv.2.1 (Real.exp_nonneg _)
  have hf := hbound _ _ henv.2.2 (Real.exp_nonneg _)
  have et : -(1/4:ℝ)*β^(2/5:ℝ)*P.tiles.card =
      (-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.tiles.card:ℕ):ℝ) := by push_cast; ring
  have ef : C*Real.exp (-β/64)*P.tiles.card =
      (C*Real.exp (-β/64)/2)*((2*P.tiles.card:ℕ):ℝ) := by push_cast; ring
  exact ⟨by simpa only [et] using ht, by simpa only [ef] using hf⟩

/-- The conversion to RG fields retains exactly two triangles per lozenge,
so the labelled bounds above use the actual field support cardinality. -/
theorem sosPlanarHistoryPattern_fieldCount (P : SosPlanarHistoryPattern) :
    (rgPlanarPatternSupportFinset P.toRG).card = 2*P.tiles.card := by
  rw [rgPlanarPatternSupportFinset_card, P.toRG_size]

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosRGPlanarLabelledScalar_zero_norm_le`

```lean
theorem sosRGPlanarLabelledScalar_zero_norm_le (β : ℝ) (P: RGPlanarPattern) (a: ENNReal)
 (w: LiquidHoneycombWeights) (y: Fin 3 → ℂ) (hy: ∀ r, ‖y r‖ = 1):
 ‖sosRGPlanarLabelledScalar β P a w y 0‖ ≤ a.toReal
```

### `sosCanonicalPlanarLabelledBounds`

```lean
theorem sosCanonicalPlanarLabelledBounds:
 ∃ C: ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: SosPlanarHistoryPattern) (w: LiquidHoneycombWeights)
 (y: Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
 ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.1 w y 0‖ ≤
 Real.exp ((-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.tiles.card:ℕ):ℝ)) ∧
 ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.2 w y 0‖ ≤
 Real.exp ((C*Real.exp (-β/64)/2)*((2*P.tiles.card:ℕ):ℝ))
```

### `sosPlanarHistoryPattern_fieldCount`

```lean
theorem sosPlanarHistoryPattern_fieldCount (P: SosPlanarHistoryPattern):
 (rgPlanarPatternSupportFinset P.toRG).card = 2*P.tiles.card
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
