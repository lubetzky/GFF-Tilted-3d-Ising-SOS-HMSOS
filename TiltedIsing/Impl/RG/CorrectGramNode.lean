-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectGramCutoff
public import TiltedIsing.Impl.RG.CorrectGramUnitLabels
public import TiltedIsing.Impl.RG.FatPatternResidualRows
import Mathlib.Tactic

/-! # Gram representation for the actual cutoff linear forms

See the proof of Lemma 5.9 [`lem:correct-gram`]. The forms retain their actual
ordinary, interior-transformed, or restricted Kasteleyn contractions.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct
namespace TiltedIsing.Impl.RG

/-- The source black linear forms, including arbitrary combinations of at
most three ordinary fields with complex coefficients of modulus at most one.
Zero coefficients represent combinations with fewer than three terms. -/
inductive CorrectGramBlackForm where
  | ordinary (x : ℤ × ℤ)
  | interior (x : ℤ × ℤ)
  | restricted (x : ℤ × ℤ) (directions : Finset (Fin 3))
  | combination (positions : Fin 3 → ℤ × ℤ) (coeff : Fin 3 → ℂ)
      (bound : ∀ r, ‖coeff r‖ ≤ 1)

/-- Actual covariance between a black form and a white field. In the
interior clause this uses the proved kernel `K g₀`, retaining the cutoff. -/
@[expose] noncomputable def correctGramCovariance (D : FirstIntegrationCutoff)
    (form : CorrectGramBlackForm) (y : ℤ × ℤ) : ℂ :=
  match form with
  | .ordinary x => firstIntegrationFastKernel D (x - y)
  | .interior x => correctFastCovarianceKernel D x y
  | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight D.weights r : ℂ) *
      firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r - y)
  | .combination x c _ => ∑ r, c r * firstIntegrationFastKernel D (x r - y)

/-- The source black-vector bound, with the distinguished interior case. -/
@[expose] noncomputable def correctGramBlackBound (C u : ℝ) (form : CorrectGramBlackForm) : ℝ :=
  match form with
  | .interior _ => 1
  | _ => C / u

/-- Concrete direct sum of the two actual momentum Hilbert spaces. -/
abbrev CorrectGramSpace := WithLp 2
  (Lp ℂ 2 fatPatternMomentumMeasure × Lp ℂ 2 fatPatternMomentumMeasure)

/-- Gram identity and all three source vector bounds. -/
@[expose] def CorrectGramRepresentation (D : FirstIntegrationCutoff) (C u : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) : Prop :=
  (∀ form y, correctGramCovariance D form y = ⟪W y, B form⟫_ℂ) ∧
    (∀ y, ‖W y‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
    (∀ form, ‖B form‖ ≤ correctGramBlackBound C u form)

/-- Deletions and unit monomial labels preserve this representation and
its actual vector norms. Unit-label Gram factors multiply the covariance. -/
@[expose] def CorrectGramDecorations (D : FirstIntegrationCutoff)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) : Prop :=
  (∀ {X Y : Type}, ∀ (r : X → CorrectGramBlackForm) (c : Y → ℤ × ℤ),
    ∀ x y, correctGramCovariance D (r x) (c y) = ⟪W (c y), B (r x)⟫_ℂ) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E],
    ∀ (a : (ℤ × ℤ) → E) (b : CorrectGramBlackForm → E),
    (∀ y, ‖a y‖ = 1) → (∀ form, ‖b form‖ = 1) →
    (∀ form y, ⟪a y ⊗ₜ[ℂ] W y, b form ⊗ₜ[ℂ] B form⟫_ℂ =
      ⟪a y, b form⟫_ℂ * correctGramCovariance D form y) ∧
    (∀ y, ‖a y ⊗ₜ[ℂ] W y‖ = ‖W y‖) ∧
    (∀ form, ‖b form ⊗ₜ[ℂ] B form‖ = ‖B form‖))

/-- The actual cutoff covariance has the source Gram representation for
every `u>0`, with a constant independent of `u`, preserved by deletions and
tensoring with unit monomial vectors. -/
theorem correctGramNode (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        CorrectGramRepresentation D C u W B ∧ CorrectGramDecorations D W B := by
  let C₀ := 1 + fatPatternGramConstant D.weights
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith [fatPatternGramConstant_nonneg D.weights]
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro u hu
  obtain ⟨W, O, I, ho, hi, hw, hI, hO⟩ := correctGramCutoff_ordinaryInterior D u hu
  let B : CorrectGramBlackForm → CorrectGramSpace := fun form =>
    match form with
    | .ordinary x => O x
    | .interior x => I x
    | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)
    | .combination x c _ => ∑ r, c r • O (x r)
  have hinner (form y) : correctGramCovariance D form y = ⟪W y, B form⟫_ℂ := by
    cases form with
    | ordinary x => exact (ho x y).symm
    | interior x => exact (hi x y).symm
    | restricted x s =>
      simp only [correctGramCovariance, B, inner_sum, inner_smul_right, ho]
    | combination x c hc =>
      simp only [correctGramCovariance, B, inner_sum, inner_smul_right, ho]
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
      change ‖∑ r ∈ s, (fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ ≤ 3 * C₀ / u
      calc
        _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ s, C₀ / u := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (fatPatternSymbolWeight_bounds D.weights r).1]
          calc
            _ ≤ 1 * ‖O (fatPatternSymbolNeighbor x r)‖ :=
              mul_le_mul_of_nonneg_right (fatPatternSymbolWeight_bounds D.weights r).2 (norm_nonneg _)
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
## Statement — `lem:correct-gram`

Lean statement, verbatim:

```lean
theorem correctGramNode (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        CorrectGramRepresentation D C u W B ∧ CorrectGramDecorations D W B
```

- Source cutoff and actual covariance, Lemma 5.9 [`lem:correct-gram`]: `D : FirstIntegrationCutoff` supplies the frozen liquid weights, the actual cutoff and its range. `correctGramCovariance` uses `firstIntegrationFastKernel D` for ordinary forms and the proved `correctFastCovarianceKernel D` for interior forms.
- Source forms, the proof of Lemma 5.9 [`lem:correct-gram`]: `CorrectGramBlackForm` consists of ordinary fields, interior transformed forms, actual directional restrictions of a three-neighbor Kasteleyn row, and arbitrary combinations `combination positions coeff bound` of three ordinary fields with complex coefficients satisfying `‖coeff r‖ ≤ 1` (zero padding includes fewer than three terms). The last covariance is the corresponding weighted sum of actual ordinary kernels. Unchanged identity-block fields are ordinary forms.
- Quantifier and constant scope: `∃ C > 0` comes before `∀ u > 0`; the proof gives `C = 3*(1+fatPatternGramConstant D.weights)`, independent of `u` and, in fact, of the cutoff radius and profile. Dependence on the liquid weights is allowed by the graph's CONSTANT_SCOPE.
- Source Hilbert space, the proof of Lemma 5.9 [`lem:correct-gram`]: `CorrectGramSpace` is the Hilbert direct sum of two normalized momentum L² spaces. This is a direct Fourier construction of the source representation; no unproved Fourier-isometry premise is used.
- Source Gram identity: the first conjunct of `CorrectGramRepresentation` is the actual covariance, with white vector in the conjugate-linear slot.
- Source white bound: its second conjunct is `‖W y‖ ≤ sqrt(1+u²)`.
- Source black bounds: its third conjunct uses `correctGramBlackBound`, equal to `1` for interior forms and `C/u` for all other forms.
- Source deletions, Lemma 5.9 [`lem:correct-gram`]; the proof of Lemma 5.9 [`lem:correct-gram`]: the first conjunct of `CorrectGramDecorations` quantifies every pair of row/column selection maps, with the identical selected vectors and hence their already-proved bounds.
- Source unit monomial vectors, Lemma 5.9 [`lem:correct-gram`]; the proof of Lemma 5.9 [`lem:correct-gram`]: the second conjunct quantifies unit labels in every complex inner-product space, proves the tensor-decorated covariance and exact preservation of each vector norm.
- Proof ingredients: simple-zero integrability, the cutoff range and the actual kernel identity are proved dependencies. No Gram representation or bound is imposed as a new source hypothesis.
- Graph dependencies: `prop:fat_pattern#residual-gram-bound` is consumed through `fatPatternGramConstant`, simple-zero reciprocal integrability and `correctGramCutoff_ordinaryInterior`; `sec:first-integration#fat-transformation` is not invoked as a premise: all exceptional combinations it produces are covered by the universal `combination` constructor. No geometric exceptional-count assertion is made here.
- Scope: the representation is proved for every individual form of the described types. It does not assert that a selected fat pattern has a prescribed number of exceptional forms; that is the separate fat-transformation target.
-/
