-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyGram
import Mathlib.Tactic

/-! # The four black forms with a family-uniform Gram constant

See the proof of Lemma 5.9 [`lem:correct-gram`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. No fixed-profile equality is used.
-/

@[expose] public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct
namespace TiltedIsing.Impl.RG

/-- Actual covariance between a black form and a white field. In the
interior clause this uses the proved kernel `K g₀`, retaining the cutoff. -/
@[expose] noncomputable def firstStepFamilyCovariance {ι : Type*} {C : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι C) (w : LiquidHoneycombWeights) (member : ι)
    (form : CorrectGramBlackForm) (y : ℤ × ℤ) : ℂ :=
  match form with
  | .ordinary x => D.kernel member (x - y)
  | .interior x => D.interior member (x-y)
  | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) *
      D.kernel member (fatPatternSymbolNeighbor x r - y)
  | .combination x c _ => ∑ r, c r * D.kernel member (x r - y)

/-- Gram identity and all three source vector bounds. -/
@[expose] def FirstStepFamilyGramRepresentation {ι : Type*} {K : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι K) (w : LiquidHoneycombWeights) (member : ι) (C u : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) : Prop :=
  (∀ form y, firstStepFamilyCovariance D w member form y = ⟪W y, B form⟫_ℂ) ∧
    (∀ y, ‖W y‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
    (∀ form, ‖B form‖ ≤ correctGramBlackBound C u form)

/-- Deletions and unit monomial labels preserve this representation and
its actual vector norms. Unit-label Gram factors multiply the covariance. -/
@[expose] def FirstStepFamilyGramDecorations {ι : Type*} {K : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι K) (w : LiquidHoneycombWeights) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) : Prop :=
  (∀ {X Y : Type}, ∀ (r : X → CorrectGramBlackForm) (c : Y → ℤ × ℤ),
    ∀ x y, firstStepFamilyCovariance D w member (r x) (c y) = ⟪W (c y), B (r x)⟫_ℂ) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E],
    ∀ (a : (ℤ × ℤ) → E) (b : CorrectGramBlackForm → E),
    (∀ y, ‖a y‖ = 1) → (∀ form, ‖b form‖ = 1) →
    (∀ form y, ⟪a y ⊗ₜ[ℂ] W y, b form ⊗ₜ[ℂ] B form⟫_ℂ =
      ⟪a y, b form⟫_ℂ * firstStepFamilyCovariance D w member form y) ∧
    (∀ y, ‖a y ⊗ₜ[ℂ] W y‖ = ‖W y‖) ∧
    (∀ form, ‖b form ⊗ₜ[ℂ] B form‖ = ‖B form‖))

/-- The actual cutoff covariance has the source Gram representation for
every `u>0`, with a constant independent of `u`, preserved by deletions and
tensoring with unit monomial vectors. -/
theorem firstStepFamily_uniformGram {ι : Type*} {K : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι K) (w : LiquidHoneycombWeights) :
    ∀ u : ℝ, 0 < u → ∀ member : ι,
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        FirstStepFamilyGramRepresentation D w member (3*K.ordinaryMass) u W B ∧ FirstStepFamilyGramDecorations D w member W B := by
  let C₀ := K.ordinaryMass
  have hC₀ : 0 < C₀ := K.ordinaryMass_pos
  intro u hu member
  obtain ⟨W, O, I, ho, hi, hw, hI, hO⟩ := firstStepFamily_ordinaryInterior D u hu member
  let B : CorrectGramBlackForm → CorrectGramSpace := fun form =>
    match form with
    | .ordinary x => O x
    | .interior x => I x
    | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)
    | .combination x c _ => ∑ r, c r • O (x r)
  have hinner (form y) : firstStepFamilyCovariance D w member form y = ⟪W y, B form⟫_ℂ := by
    cases form with
    | ordinary x => exact (ho x y).symm
    | interior x => exact (hi x y).symm
    | restricted x s =>
      simp only [firstStepFamilyCovariance, B, inner_sum, inner_smul_right, ho]
    | combination x c hc =>
      simp only [firstStepFamilyCovariance, B, inner_sum, inner_smul_right, ho]
  refine ⟨W, B, ⟨hinner, hw, ?_⟩, ?_⟩
  · intro form
    cases form with
    | ordinary x =>
      change ‖O x‖ ≤ 3 * C₀ / u
      have hbound := hO x
      change ‖O x‖ ≤ C₀ / u at hbound
      calc
        _ ≤ C₀ / u := hbound
        _ ≤ 3 * C₀ / u := by rw [mul_div_assoc]; nlinarith [div_pos hC₀ hu]
    | interior x => exact hI x
    | restricted x s =>
      change ‖∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ ≤ 3 * C₀ / u
      calc
        _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight w r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ s, C₀ / u := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (fatPatternSymbolWeight_bounds w r).1]
          calc
            _ ≤ 1 * ‖O (fatPatternSymbolNeighbor x r)‖ :=
              mul_le_mul_of_nonneg_right (fatPatternSymbolWeight_bounds w r).2 (norm_nonneg _)
            _ ≤ C₀ / u := by simpa using hO _
        _ ≤ 3 * C₀ / u := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hs : s.card ≤ 3 := by simpa using s.card_le_univ
          calc
            _ ≤ 3 * (C₀ / u) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (div_pos hC₀ hu).le
            _ = _ := by ring
    | combination x c hc =>
      change ‖∑ r, c r • O (x r)‖ ≤ 3 * C₀ / u
      calc
        _ ≤ ∑ r, ‖c r • O (x r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin 3, C₀ / u := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul]
          calc
            _ ≤ 1 * ‖O (x r)‖ := mul_le_mul_of_nonneg_right (hc r) (norm_nonneg _)
            _ ≤ C₀ / u := by simpa using hO (x r)
        _ = 3 * C₀ / u := by simp; ring
  · refine ⟨?_, ?_⟩
    · intro X Y r c x y
      exact hinner _ _
    · intro E _ _ a b ha hb
      obtain ⟨ht, hwa, hbb⟩ := correctGram_unitLabels W B a b ha hb
      exact ⟨fun form y => by rw [ht, ← hinner], hwa, hbb⟩

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamily_uniformGram`

Verbatim Lean statement:

```lean
theorem firstStepFamily_uniformGram {ι : Type*} {K : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι K) (w : LiquidHoneycombWeights) :
    ∀ u : ℝ, 0 < u → ∀ member : ι,
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        FirstStepFamilyGramRepresentation D w member (3*K.ordinaryMass) u W B ∧ FirstStepFamilyGramDecorations D w member W B
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
-/
