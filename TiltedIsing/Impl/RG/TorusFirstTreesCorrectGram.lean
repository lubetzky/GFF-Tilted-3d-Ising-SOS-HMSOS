-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepTorusGram
public import TiltedIsing.Impl.RG.CorrectGramNode
import Mathlib.Tactic

/-! # The actual corrected Gram bound on twisted torus grids

This is the finite-grid port of `lem:correct-gram`: ordinary fast fields, interior transformed
fields, restricted Kasteleyn rows, and bounded three-term combinations use the actual shifted
quotient-character grid (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- The direct-sum Hilbert carrier for the twisted finite-grid corrected Gram representation. -/
abbrev TorusFirstStepCorrectGramSpace (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :=
  WithLp 2 (Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) ×
    Lp ℂ 2 (torusFirstStepGridMeasure Γ τ))

/-- A unit-modulus site character on the shifted finite momentum grid. -/
@[expose] noncomputable def torusFirstStepGridCharacter
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing q (torusFirstStepIntegerPoint x) : ℂ))

private theorem torusFirstStepGridMeasure_isFinite
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :
    IsFiniteMeasure (torusFirstStepGridMeasure Γ τ) := by
  unfold torusFirstStepGridMeasure infraredDiscreteMomentumMeasure
  have hsmul (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
      IsFiniteMeasure (ENNReal.ofReal (↑(Fintype.card ((ℤ × ℤ) ⧸ Γ)) : ℝ)⁻¹ •
        Measure.dirac (torusFirstStepGridPoint Γ τ χ)) := by
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  letI (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) := hsmul χ
  infer_instance

theorem torusFirstStepGridCharacter_memLp
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (x : ℤ × ℤ) :
    MemLp (torusFirstStepGridCharacter Γ τ x) 2 (torusFirstStepGridMeasure Γ τ) := by
  letI := torusFirstStepGridMeasure_isFinite Γ τ
  have hc : Continuous (torusFirstStepGridCharacter Γ τ x) := by
    fun_prop [torusFirstStepGridCharacter, torusFirstStepIntegerPoint, momentumPairing]
  apply MemLp.of_bound hc.aestronglyMeasurable 1
  filter_upwards [] with q
  simp [torusFirstStepGridCharacter, Complex.norm_exp_I_mul_ofReal]

theorem torusFirstStepGridCharacter_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (x : ℤ × ℤ) :
    ‖(torusFirstStepGridCharacter_memLp Γ τ x).toLp
      (torusFirstStepGridCharacter Γ τ x)‖ = 1 := by
  letI := torusFirstStepGridMeasure_isFinite Γ τ
  have hnorm := infraredGram_toLp_norm_sq (torusFirstStepGridCharacter_memLp Γ τ x)
  have hv : 0 ≤ (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ := by positivity
  have hmass : (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ *
      (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) = 1 := by
    have hp : 0 < (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) := by positivity
    field_simp
  have hi : (∫ q, ‖torusFirstStepGridCharacter Γ τ x q‖ ^ 2
      ∂torusFirstStepGridMeasure Γ τ) = 1 := by
    rw [torusFirstStepGridMeasure, infraredDiscreteMomentum_integral Finset.univ
      (torusFirstStepGridPoint Γ τ) _ hv]
    simp only [torusFirstStepGridCharacter, Complex.norm_exp_I_mul_ofReal, one_pow,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) =
      Fintype.card ((ℤ × ℤ) ⧸ Γ) by simp]
    have hmass' : (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ *
        ((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) * 1) = 1 := by
      simpa using hmass
    simpa [smul_eq_mul] using hmass'
  rw [hi] at hnorm
  nlinarith [norm_nonneg ((torusFirstStepGridCharacter_memLp Γ τ x).toLp
    (torusFirstStepGridCharacter Γ τ x))]

/-- The actual interior multiplier's twisted-grid covariance. -/
@[expose] noncomputable def torusFirstStepInteriorGridCovariance
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) (x y : ℤ × ℤ) : ℂ :=
  ⟪(torusFirstStepGridCharacter_memLp Γ τ y).toLp
      (torusFirstStepGridCharacter Γ τ y),
    (torusFirstStepInteriorVector_memLp D Γ τ x).toLp
      (torusFirstStepInteriorVectorFunction D Γ τ x)⟫_ℂ

/-- Corrected covariance on the finite shifted momentum grid. -/
@[expose] noncomputable def torusFirstStepCorrectGramCovariance
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (form : CorrectGramBlackForm) (y : ℤ × ℤ) : ℂ :=
  match form with
  | .ordinary x => torusFirstStepFastGridCovariance D Γ τ x y
  | .interior x => torusFirstStepInteriorGridCovariance D Γ τ x y
  | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight D.weights r : ℂ) *
      torusFirstStepFastGridCovariance D Γ τ (fatPatternSymbolNeighbor x r) y
  | .combination x c _ => ∑ r, c r * torusFirstStepFastGridCovariance D Γ τ (x r) y

/-- The torus analogue of the source Gram identity and vector-size tradeoff. -/
@[expose] def TorusFirstStepCorrectGramRepresentation
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) (C u : ℝ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ) : Prop :=
  (∀ form y, torusFirstStepCorrectGramCovariance D Γ τ form y = ⟪W y, B form⟫_ℂ) ∧
    (∀ y, ‖W y‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
    (∀ form, ‖B form‖ ≤ correctGramBlackBound C u form)

/-- Deletions and unit-vector decorations for the torus Gram family. -/
@[expose] def TorusFirstStepCorrectGramDecorations
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ) : Prop :=
  (∀ {X Y : Type}, ∀ (r : X → CorrectGramBlackForm) (c : Y → ℤ × ℤ),
    ∀ x y, torusFirstStepCorrectGramCovariance D Γ τ (r x) (c y) =
      ⟪W (c y), B (r x)⟫_ℂ) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E],
    ∀ (a : (ℤ × ℤ) → E) (b : CorrectGramBlackForm → E),
    (∀ y, ‖a y‖ = 1) → (∀ form, ‖b form‖ = 1) →
    (∀ form y, ⟪a y ⊗ₜ[ℂ] W y, b form ⊗ₜ[ℂ] B form⟫_ℂ =
      ⟪a y, b form⟫_ℂ * torusFirstStepCorrectGramCovariance D Γ τ form y) ∧
    (∀ y, ‖a y ⊗ₜ[ℂ] W y‖ = ‖W y‖) ∧
    (∀ form, ‖b form ⊗ₜ[ℂ] B form‖ = ‖B form‖))

/-- Finite-grid Gram identity for the interior multiplier. -/
private theorem torusFirstStepInteriorGrid_inner
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (x y : ℤ × ℤ) :
    ⟪(torusFirstStepGridCharacter_memLp Γ τ y).toLp
        (torusFirstStepGridCharacter Γ τ y),
      (torusFirstStepInteriorVector_memLp D Γ τ x).toLp
        (torusFirstStepInteriorVectorFunction D Γ τ x)⟫_ℂ =
      torusFirstStepInteriorGridCovariance D Γ τ x y := by
  change
    ⟪(torusFirstStepGridCharacter_memLp Γ τ y).toLp
        (torusFirstStepGridCharacter Γ τ y),
      (torusFirstStepInteriorVector_memLp D Γ τ x).toLp
        (torusFirstStepInteriorVectorFunction D Γ τ x)⟫_ℂ =
    ⟪(torusFirstStepGridCharacter_memLp Γ τ y).toLp
        (torusFirstStepGridCharacter Γ τ y),
      (torusFirstStepInteriorVector_memLp D Γ τ x).toLp
        (torusFirstStepInteriorVectorFunction D Γ τ x)⟫_ℂ
  rfl

/-- The twisted finite-grid version of `lem:correct-gram`, including the actual restricted and
three-term exceptional forms. The constant depends on the cutoff, but not on the quotient,
unitary twist, or `u`; deletions and unit labels preserve the same representation. -/
theorem torusFirstStep_torusCorrectGram_node (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1),
        ∀ u : ℝ, 0 < u →
          ∃ (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
            (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ),
            TorusFirstStepCorrectGramRepresentation D Γ τ C u W B ∧
              TorusFirstStepCorrectGramDecorations D Γ τ W B := by
  obtain ⟨C₀, hC₀, hfast⟩ := torusFirstStep_torusGram_node D
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro Γ inst τ hτ u hu
  obtain ⟨A, O₀, hinner, hA, hO₀, hinterior⟩ := hfast Γ τ hτ
  let δ : (ℤ × ℤ) → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) := fun y =>
    (torusFirstStepGridCharacter_memLp Γ τ y).toLp (torusFirstStepGridCharacter Γ τ y)
  let I₀ : (ℤ × ℤ) → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ) := fun x =>
    (torusFirstStepInteriorVector_memLp D Γ τ x).toLp
      (torusFirstStepInteriorVectorFunction D Γ τ x)
  have hδ : ∀ y, ‖δ y‖ ≤ 1 := by
    intro y
    change ‖(torusFirstStepGridCharacter_memLp Γ τ y).toLp
      (torusFirstStepGridCharacter Γ τ y)‖ ≤ 1
    rw [torusFirstStepGridCharacter_norm]
  have hI : ∀ x, ‖I₀ x‖ ≤ 1 := by
    intro x
    exact torusFirstStepInteriorVector_norm_le_one D Γ τ x
  have hA' : ∀ y, ‖A y‖ ≤ Real.sqrt C₀ := by
    intro y
    apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
    exact hA y
  have hO₀' : ∀ x, ‖O₀ x‖ ≤ Real.sqrt C₀ := by
    intro x
    apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
    exact hO₀ x
  obtain ⟨W₀, O, I, hOrd, hInt, hW, hIn, hOrdNorm⟩ :=
    correctGram_directSum_tradeoff δ I₀ A O₀ C₀ hC₀ u hu hδ hI hA' hO₀'
  let B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ := fun form =>
    match form with
    | .ordinary x => O x
    | .interior x => I x
    | .restricted x s => ∑ r ∈ s,
        (fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)
    | .combination x c _ => ∑ r, c r • O (x r)
  have hrep : TorusFirstStepCorrectGramRepresentation D Γ τ (3 * C₀) u W₀ B := by
    refine ⟨?_, hW, ?_⟩
    · intro form y
      cases form with
      | ordinary x =>
          change torusFirstStepFastGridCovariance D Γ τ x y = _
          calc
            _ = ⟪A y, O₀ x⟫_ℂ := hinner x y
            _ = ⟪W₀ y, O x⟫_ℂ := (hOrd x y).symm
      | interior x =>
          change torusFirstStepInteriorGridCovariance D Γ τ x y = _
          calc
            _ = ⟪δ y, I₀ x⟫_ℂ := (torusFirstStepInteriorGrid_inner D Γ τ x y).symm
            _ = ⟪W₀ y, I x⟫_ℂ := (hInt x y).symm
      | restricted x s =>
          simp only [torusFirstStepCorrectGramCovariance, B, inner_sum, inner_smul_right]
          apply Finset.sum_congr rfl
          intro r hr
          rw [hOrd, hinner]
      | combination x c hc =>
          simp only [torusFirstStepCorrectGramCovariance, B, inner_sum, inner_smul_right]
          apply Finset.sum_congr rfl
          intro r hr
          rw [hOrd, hinner]
    · intro form
      cases form with
      | ordinary x =>
          change ‖O x‖ ≤ correctGramBlackBound (3 * C₀) u (.ordinary x)
          change ‖O x‖ ≤ 3 * C₀ / u
          calc
            _ ≤ C₀ / u := hOrdNorm x
            _ ≤ 3 * C₀ / u := by rw [mul_div_assoc]; nlinarith [div_pos hC₀ hu]
      | interior x => exact hIn x
      | restricted x s =>
          change ‖∑ r ∈ s,
            (fatPatternSymbolWeight D.weights r : ℂ) • O (fatPatternSymbolNeighbor x r)‖ ≤
              3 * C₀ / u
          calc
            _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight D.weights r : ℂ) •
                O (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
            _ ≤ ∑ _r ∈ s, C₀ / u := by
              apply Finset.sum_le_sum
              intro r hr
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (fatPatternSymbolWeight_bounds D.weights r).1]
              calc
                _ ≤ 1 * ‖O (fatPatternSymbolNeighbor x r)‖ :=
                  mul_le_mul_of_nonneg_right
                    (fatPatternSymbolWeight_bounds D.weights r).2 (norm_nonneg _)
                _ ≤ C₀ / u := by simpa using hOrdNorm (fatPatternSymbolNeighbor x r)
            _ ≤ 3 * C₀ / u := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hs : s.card ≤ 3 := by simpa using s.card_le_univ
              calc
                _ ≤ 3 * (C₀ / u) := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hs) (div_pos hC₀ hu).le
                _ = _ := by ring
      | combination x c hc =>
          change ‖∑ r : Fin 3, c r • O (x r)‖ ≤ 3 * C₀ / u
          calc
            _ ≤ ∑ r : Fin 3, ‖c r • O (x r)‖ := norm_sum_le _ _
            _ ≤ ∑ _r : Fin 3, C₀ / u := by
              apply Finset.sum_le_sum
              intro r hr
              rw [norm_smul]
              calc
                _ ≤ 1 * ‖O (x r)‖ := mul_le_mul_of_nonneg_right (hc r) (norm_nonneg _)
                _ ≤ C₀ / u := by simpa using hOrdNorm (x r)
            _ = 3 * C₀ / u := by simp; ring
  have hdeco : TorusFirstStepCorrectGramDecorations D Γ τ W₀ B := by
    refine ⟨?_, ?_⟩
    · intro X Y r c x y
      exact hrep.1 (r x) (c y)
    · intro E _ _ a b ha hb
      obtain ⟨hunit, hnW, hnB⟩ := correctGram_unitLabels W₀ B a b ha hb
      refine ⟨?_, hnW, hnB⟩
      intro form y
      rw [hunit, hrep.1 form y]
  exact ⟨W₀, B, hrep, hdeco⟩

/-! ## `thm:torus-first-step#torus-gram` (corrected torus port)

Lean statement (verbatim):

```lean
theorem torusFirstStep_torusCorrectGram_node (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1),
        ∀ u : ℝ, 0 < u →
          ∃ (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
            (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ),
            TorusFirstStepCorrectGramRepresentation D Γ τ C u W B ∧
              TorusFirstStepCorrectGramDecorations D Γ τ W B
```

- Fixed cutoff `D`: supplies the actual `χ_d`, fast multiplier, and liquid weights.
- Quotient and boundary character: `Γ` ranges over every finite quotient of the lattice and
  `τ` over every unitary boundary character; both are inside the uniform bounds.
- Tradeoff parameter: `u > 0` is quantified after the cutoff and the Gram constant `C`.
- Covariance conclusion: `TorusFirstStepCorrectGramRepresentation` covers ordinary, interior,
  restricted Kasteleyn, and bounded three-term combination forms on the normalized shifted grid.
- Stability conclusion: `TorusFirstStepCorrectGramDecorations` states persistence under arbitrary
  row/column selection and tensoring with unit vectors.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`], read together with `lem:correct-gram` the proof of Lemma 5.9 [`lem:correct-gram`].
-/

end TiltedIsing.Impl.RG

end
