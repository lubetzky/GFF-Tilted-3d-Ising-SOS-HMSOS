-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformFastJets
public import TiltedIsing.Impl.RG.TorusFirstTreesCorrectGram
import Mathlib.Tactic

/-! # Common finite-grid Gram constants for the bare witness cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG MeasureTheory
open scoped InnerProductSpace BigOperators

private theorem torusGram_of_multiplierBound (D : FirstIntegrationCutoff) (C : ℝ)
    (hC : ∀ k ∈ momentumSquare, ‖firstIntegrationFastMultiplier D k‖ ≤ C) :
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1),
        ∃ A B : (ℤ × ℤ) → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ),
          (∀ x y, torusFirstStepFastGridCovariance D Γ τ x y = ⟪A y, B x⟫_ℂ) ∧
          (∀ x, ‖A x‖ ^ 2 ≤ C) ∧
          (∀ x, ‖B x‖ ^ 2 ≤ C) ∧
          (∀ x, ‖(torusFirstStepInteriorVector_memLp D Γ τ x).toLp
            (torusFirstStepInteriorVectorFunction D Γ τ x)‖ ≤ 1) := by
  intro Γ _ τ hτ
  let point := torusFirstStepGridPoint Γ τ
  let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
  have hv : 0 ≤ v := by dsimp [v]; positivity
  obtain ⟨A, B, hinner, hnormA, hnormB⟩ :=
    infraredDiscreteGram_representation Finset.univ point v hv
      (firstIntegrationFastMultiplier D)
  have hcard : Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) =
      Fintype.card ((ℤ × ℤ) ⧸ Γ) := by simp
  have hmass : v * (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) = 1 := by
    dsimp [v]
    have hpos : 0 < (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) := by positivity
    field_simp
  have hmult (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
      ‖firstIntegrationFastMultiplier D (point χ)‖ ≤ C := by
    exact hC _ (singularTwistTorusMomentum_mem Γ τ χ)
  have hsum : v * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      ‖firstIntegrationFastMultiplier D (point χ)‖ ≤ C := by
    calc
      _ ≤ v * (Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℝ) * C := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hv
        calc
          _ ≤ ∑ _χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ, C :=
            Finset.sum_le_sum fun χ _ => hmult χ
          _ = _ := by simp
      _ = C := by rw [hcard, hmass]; ring
  refine ⟨fun x => A (-torusFirstStepIntegerPoint x),
    fun x => B (-torusFirstStepIntegerPoint x), ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := hinner (-torusFirstStepIntegerPoint y) (-torusFirstStepIntegerPoint x)
    have hcoord : -torusFirstStepIntegerPoint y - -torusFirstStepIntegerPoint x =
        torusFirstStepIntegerPoint x - torusFirstStepIntegerPoint y := by
      ext <;> simp [torusFirstStepIntegerPoint] <;> ring
    rw [hcoord] at h
    convert h using 1 <;>
      simp only [point, v, torusFirstStepGridPoint,
        torusFirstStepFastGridCovariance]
    all_goals rfl
  · intro x
    calc
      _ = v * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          ‖firstIntegrationFastMultiplier D (point χ)‖ := hnormA _
      _ ≤ C := hsum
  · intro x
    calc
      _ = v * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          ‖firstIntegrationFastMultiplier D (point χ)‖ := hnormB _
      _ ≤ C := hsum
  · intro x
    exact torusFirstStepInteriorVector_norm_le_one D Γ τ x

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

private theorem correctGram_of_multiplierBound (D : FirstIntegrationCutoff) (C₀ : ℝ)
    (hC₀ : 0 < C₀)
    (hC : ∀ k ∈ momentumSquare, ‖firstIntegrationFastMultiplier D k‖ ≤ C₀) :
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1),
        ∀ u : ℝ, 0 < u →
          ∃ (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
            (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ),
            TorusFirstStepCorrectGramRepresentation D Γ τ (3*C₀) u W B := by
  intro Γ inst τ hτ u hu
  obtain ⟨A, O₀, hinner, hA, hO₀, hinterior⟩ := torusGram_of_multiplierBound D C₀ hC Γ τ hτ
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
  exact ⟨W₀, B, hrep⟩

/-- Common corrected Gram constant for all weights in a compact liquid family,
for every first-step cutoff using the fixed profile with a positive radius floor.
The same constant controls ordinary and exceptional forms; the interior form
has norm at most one, uniformly in the torus and twist (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem witnessFirstStep_correctGram_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ K, ∀ D : FirstIntegrationCutoff,
      D.weights = w.toLiquidHoneycombWeights → d₀ ≤ D.d.1 →
      FirstParametersUsesProfile D firstParametersProfile →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
        ∀ u : ℝ, 0 < u →
          ∃ (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
            (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ),
              TorusFirstStepCorrectGramRepresentation D Γ τ C u W B := by
  obtain ⟨A, B, hA, _, hj⟩ := witnessFirstStep_fastMultiplier_jets_uniform K hK d₀ hd₀
  refine ⟨3*A, by positivity, ?_⟩
  intro w hw D hD hd hp Γ inst τ hτ u hu
  apply correctGram_of_multiplierBound D A hA _ Γ τ hτ u hu
  intro k hk
  have h := hj w hw D hD hd hp k hk 0 0
  simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using h

end TiltedIsing.Impl.Transfer
