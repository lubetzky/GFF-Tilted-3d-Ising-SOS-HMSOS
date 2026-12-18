-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsEntropy
public import TiltedIsing.Impl.RG.ExactSectorSourceBounds

/-! # Source factors for the actual canonical SOS interaction
§4.2 [`sec:sos-canonical`]. The estimates retain the source Taylor radius explicitly
and apply to absolute internal coefficients after all histories are summed. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
local instance t108CanonicalFermionsSourceBoundsInstance1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance t108CanonicalFermionsSourceBoundsInstance2 (n Θ₁ Θ₂ : ℕ+) : Fintype (PeriodicTile n Θ₁ Θ₂) := Fintype.ofFinite _

/-- The thin/fat source and field-count bounds, conditional only on the
exact mixed-envelope statement. This is the numerical/source-factor part
of `#grassmann-bounds`, not a replacement for its full algebra clause. -/
theorem sosCanonicalFermions_sourceBounds_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
        (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P F : Finset (PeriodicTile n Θ₁ Θ₂))
        (ω : Fin 3 → ℝ), (∀ r, 0 < ω r ∧ ω r ≤ 1) →
      ∀ (y : Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
      ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ),
      (∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ) → (∀ e ∈ P, e ∉ F → A e = 0) →
      let a := sosCanonicalCoefficients K hK B P
      ‖exactSectorInteractionScalar a.2.1 P ω y A‖ ≤
        Real.exp ((-(1/8:ℝ) * β^(2/5:ℝ)) * ((2*P.card : ℕ):ℝ)) * Real.exp (ρ*(P ∩ F).card) ∧
      ‖exactSectorInteractionScalar a.2.2 P ω y A‖ ≤
        Real.exp ((C * Real.exp (-β/64) / 2) * ((2*P.card : ℕ):ℝ)) * Real.exp (ρ*(P ∩ F).card) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosCanonicalCoefficients_envelopes
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  intro K hK n Θ₁ Θ₂ B P F ω hω y hy A ρ hA hzero
  have henv := hb β hβ K hK n Θ₁ Θ₂ B P
  have bound (a : ENNReal) (b : ℝ) (hab : a ≤ ENNReal.ofReal b) (hb : 0 ≤ b) :
      ‖exactSectorInteractionScalar a P ω y A‖ ≤ b * Real.exp (ρ*(P ∩ F).card) := by
    apply (exactSectorInteractionScalar_norm_le a P F ω hω y hy A ρ hA hzero).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hab).trans_eq (ENNReal.toReal_ofReal hb)
  have ht := bound _ _ henv.2.1 (Real.exp_nonneg _)
  have hf := bound _ _ henv.2.2 (Real.exp_nonneg _)
  have et : -(1/4:ℝ)*β^(2/5:ℝ)*P.card =
      (-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.card:ℕ):ℝ) := by push_cast; ring
  have ef : C*Real.exp (-β/64)*P.card =
      (C*Real.exp (-β/64)/2)*((2*P.card:ℕ):ℝ) := by push_cast; ring
  exact ⟨by simpa only [et] using ht, by simpa only [ef] using hf⟩

/-- Entire source dependence of the actual summed SOS coefficient, for
all fixed twists and weights. No matrix inverse is used. -/
theorem sosCanonicalInteraction_entire
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (ω : Fin 3 → ℝ) (y : Fin 3 → ℂ) :
    Differentiable ℂ (fun A : PeriodicTile n Θ₁ Θ₂ → ℂ =>
      exactSectorInteractionScalar (sosCanonicalCoefficients K hK B P).1 P ω y A) := by
  unfold exactSectorInteractionScalar
  fun_prop

end
end TiltedIsing.Impl.Sos
end

/-!
## `partial thm:history-rg-input#grassmann-bounds`

Source: §4.2 [`sec:sos-canonical`]. All statements are verbatim in the module namespace and section context.

```lean
theorem sosCanonicalFermions_sourceBounds_of_mixedEnvelopes
 (_hMixed: SosMixedEnvelopesStatement):
 ∃ C: ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P F: Finset (PeriodicTile n Θ₁ Θ₂))
 (ω : Fin 3 → ℝ), (∀ r, 0 < ω r ∧ ω r ≤ 1) →
 ∀ (y: Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
 ∀ (A: PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ),
 (∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ) → (∀ e ∈ P, e ∉ F → A e = 0) →
 let a := sosCanonicalCoefficients K hK B P
 ‖exactSectorInteractionScalar a.2.1 P ω y A‖ ≤
 Real.exp ((-(1/8:ℝ) * β^(2/5:ℝ)) * ((2*P.card: ℕ):ℝ)) * Real.exp (ρ*(P ∩ F).card) ∧
 ‖exactSectorInteractionScalar a.2.2 P ω y A‖ ≤
 Real.exp ((C * Real.exp (-β/64) / 2) * ((2*P.card: ℕ):ℝ)) * Real.exp (ρ*(P ∩ F).card)
```

```lean
theorem sosCanonicalInteraction_entire
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (ω : Fin 3 → ℝ) (y: Fin 3 → ℂ):
 Differentiable ℂ (fun A: PeriodicTile n Θ₁ Θ₂ → ℂ =>
 exactSectorInteractionScalar (sosCanonicalCoefficients K hK B P).1 P ω y A)
```

* The source-bound helper has only the additional premise `SosMixedEnvelopesStatement`. It does not claim the complete Grassmann source node.
* Absolute C is before β, all slope ranges, periods, patterns and sources; all actual source scale objects are universal.
* Normalized positive internal weights and unit-modulus twists are the explicit hypotheses; singular twists cause no inverse in this statement.
* F is any fixed source set, A vanishes off it, and the displayed bound on each marked source is ρ.
* Both thin and fat scalar bounds use field count `2|P|` and retain exactly `exp(ρ|P∩F|)`; this is at most `exp(ρ|P|)` for nonnegative ρ.
* The companion differentiability theorem proves entire source dependence of the actual full summed coefficient. Exact gauge identities and the complete four-clause RG packaging are separate obligations.
-/
