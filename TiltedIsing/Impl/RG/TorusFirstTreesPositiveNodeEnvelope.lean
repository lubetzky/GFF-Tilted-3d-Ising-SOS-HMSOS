-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesSingleNodeWick
public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Positive occurrence envelopes for torus Wick nodes

The torus single-node Wick expansion is bounded by a positive product over the original white
and black occurrences. This is the coefficient-after-contraction estimate needed before summing
over rooted supports (Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The positive one-node occurrence envelope for the actual twisted-grid partial-Wick sum.
Each white and black occurrence is allowed independently to be an external leg or a Gram leg.
The inserted factors also cover occurrences selected by an inter-node contraction tree. -/
@[expose] noncomputable def torusFirstTreesPositiveOccurrenceEnvelope
    {q : ℕ} (C : ℝ) (whiteExternal blackExternal : Fin q → ℝ) : ℝ :=
  firstNodeOccurrenceEnvelope whiteExternal (fun _ => Real.sqrt C)
    blackExternal (fun _ => Real.sqrt C)

/-- The actual finite twisted-grid partial-Wick sum is bounded by its positive occurrence
envelope, uniformly over the finite quotient and unitary boundary character. -/
theorem torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i),
        torusFirstStepPartialWickContractionSum D Γ τ black white
          whiteExternal blackExternal ≤
          torusFirstTreesPositiveOccurrenceEnvelope C whiteExternal blackExternal := by
  obtain ⟨C, hC, hbound⟩ := torusSingleNodePartialWick_le_occurrenceEnvelope D
  refine ⟨C, hC, ?_⟩
  intro Γ inst τ hτ q black white whiteExternal blackExternal hwhite hblack
  simpa [torusFirstTreesPositiveOccurrenceEnvelope] using
    hbound Γ τ hτ black white whiteExternal blackExternal hwhite hblack

/-- Thin one-node bound from the positive Wick envelope. The coefficient and each external
occurrence have their own factors before any support or root sum is taken. -/
theorem torusFirstTrees_thinPositiveNodeEnvelope_le
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i)
        (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 ≤ ε)
        (hwhiteCost : ∀ i, whiteExternal i + Real.sqrt C ≤ K)
        (hblackCost : ∀ i, blackExternal i + Real.sqrt C ≤ K)
        (coefficient : ℂ)
        (hcoefficient : ‖coefficient‖ ≤ ε ^ (2 * q)),
        ‖coefficient‖ *
            torusFirstStepPartialWickContractionSum D Γ τ black white
              whiteExternal blackExternal ≤ (K * ε) ^ (2 * q) := by
  obtain ⟨C, hC, hbound⟩ := torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope D
  refine ⟨C, hC, ?_⟩
  intro Γ inst τ hτ q black white whiteExternal blackExternal hwhite hblack
    K ε hK hε hwhiteCost hblackCost coefficient hcoefficient
  have hpositive : 0 ≤ torusFirstTreesPositiveOccurrenceEnvelope C
      whiteExternal blackExternal := by
    rw [torusFirstTreesPositiveOccurrenceEnvelope, firstNodeOccurrenceEnvelope,
      firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => add_nonneg (hwhite i) (Real.sqrt_nonneg C))
      (Finset.prod_nonneg fun i _ => add_nonneg (hblack i) (Real.sqrt_nonneg C))
  calc
    ‖coefficient‖ *
        torusFirstStepPartialWickContractionSum D Γ τ black white
          whiteExternal blackExternal ≤
      ‖coefficient‖ * torusFirstTreesPositiveOccurrenceEnvelope C
        whiteExternal blackExternal :=
      mul_le_mul_of_nonneg_left
        (hbound Γ τ hτ black white whiteExternal blackExternal hwhite hblack)
        (norm_nonneg coefficient)
    _ ≤ (K * ε) ^ (2 * q) := by
      unfold torusFirstTreesPositiveOccurrenceEnvelope
      exact firstNode_thin_envelope_le_of_costs
        whiteExternal (fun _ => Real.sqrt C) blackExternal (fun _ => Real.sqrt C)
        K ε coefficient (by linarith) hε hwhite (fun _ => Real.sqrt_nonneg C)
        hblack (fun _ => Real.sqrt_nonneg C) hwhiteCost hblackCost hcoefficient

/-- Fat one-node bound after the actual patch determinant transformation. The selected patch
contributes the determinant denominator; exceptional black occurrences are isolated in `E`.
The determinant gain and exceptional count are kept as explicit finite patch inputs so this
arithmetic lemma composes directly with the torus entropy-patch transformation. -/
theorem torusFirstTrees_fatPositiveNodeEnvelope_le
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i)
        (E : Finset (Fin q)) (P η ε u Cext d A : ℝ)
        (hCext : 0 ≤ Cext) (hA : 1 ≤ A)
        (hwhiteCost : ∀ i, whiteExternal i + Real.sqrt C ≤
          Real.sqrt (1 + u ^ 2) + Cext * Real.sqrt d)
        (hblackOrdinary : ∀ i, i ∉ E → blackExternal i + Real.sqrt C ≤
          1 + Cext * Real.sqrt d)
        (hblackExceptional : ∀ i, i ∈ E → blackExternal i + Real.sqrt C ≤ A)
        (hcount : (E.card : ℝ) ≤ η * (2 * q))
        (coefficient determinant : ℂ)
        (hcoefficient : ‖coefficient‖ ≤ Real.exp (ε * (2 * q)))
        (hdeterminant : Real.exp ((P - η) * q) ≤ ‖determinant‖),
        ‖coefficient / determinant‖ *
            torusFirstStepPartialWickContractionSum D Γ τ black white
              whiteExternal blackExternal ≤
          Real.exp ((-(P - η) / 2 + ε + (u ^ 2 / 2 + Cext * Real.sqrt d) +
            η * Real.log A) * (2 * q)) := by
  obtain ⟨C, hC, hbound⟩ := torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope D
  refine ⟨C, hC, ?_⟩
  intro Γ inst τ hτ q black white whiteExternal blackExternal hwhite hblack E
    P η ε u Cext d A hCext hA hwhiteCost hblackOrdinary hblackExceptional
    hcount coefficient determinant hcoefficient hdeterminant
  calc
    ‖coefficient / determinant‖ *
        torusFirstStepPartialWickContractionSum D Γ τ black white
          whiteExternal blackExternal ≤
      ‖coefficient / determinant‖ *
        torusFirstTreesPositiveOccurrenceEnvelope C whiteExternal blackExternal :=
      mul_le_mul_of_nonneg_left
        (hbound Γ τ hτ black white whiteExternal blackExternal hwhite hblack)
        (norm_nonneg _)
    _ ≤ Real.exp ((-(P - η) / 2 + ε + (u ^ 2 / 2 + Cext * Real.sqrt d) +
        η * Real.log A) * (2 * q)) := by
      unfold torusFirstTreesPositiveOccurrenceEnvelope
      exact firstNode_fat_envelope_le_of_costs E whiteExternal
        (fun _ => Real.sqrt C) blackExternal (fun _ => Real.sqrt C)
        P η ε u Cext d A coefficient determinant hCext hA hwhite
        (fun _ => Real.sqrt_nonneg C) hblack (fun _ => Real.sqrt_nonneg C)
        hwhiteCost hblackOrdinary hblackExceptional hcount hcoefficient hdeterminant

/-! ## Statements

### Positive twisted-grid Wick envelope

Lean statement, verbatim:

```lean
theorem torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i),
        torusFirstStepPartialWickContractionSum D Γ τ black white
          whiteExternal blackExternal ≤
          torusFirstTreesPositiveOccurrenceEnvelope C whiteExternal blackExternal
```

* The matrix entries are the actual twisted-grid fast covariance from `D`, `Γ`, and `τ`.
* `hwhite` and `hblack` are the nonnegative external-leg costs on the two occurrence sets.
* The conclusion bounds the finite partial-Wick sum by the positive product envelope with one
  Gram cost `sqrt C` for every uncontracted white or black occurrence.
* Uniformity over torus and twist follows from `torusFirstStep_torusGram_node` through
  `torusSingleNodePartialWick_le_occurrenceEnvelope`.
* Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Thin one-node estimate

Lean statement, verbatim:

```lean
theorem torusFirstTrees_thinPositiveNodeEnvelope_le
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i)
        (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 ≤ ε)
        (hwhiteCost : ∀ i, whiteExternal i + Real.sqrt C ≤ K)
        (hblackCost : ∀ i, blackExternal i + Real.sqrt C ≤ K)
        (coefficient : ℂ)
        (hcoefficient : ‖coefficient‖ ≤ ε ^ (2 * q)),
        ‖coefficient‖ *
            torusFirstStepPartialWickContractionSum D Γ τ black white
              whiteExternal blackExternal ≤ (K * ε) ^ (2 * q)
```

* `hcoefficient` is the thin coefficient cost before summing patterns.
* `hwhiteCost` and `hblackCost` bound each positive external-plus-Gram occurrence factor by
  the common node factor `K`.
* Conclusion: the positive one-node envelope is at most `(K * ε)^(2*q)`.
* The argument is the torus partial-Wick majorant followed by the finite positive occurrence
  product estimate from `FirstNodeEnvelope`.
* Source: Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`].

### Fat one-node estimate

Lean statement, verbatim:

```lean
theorem torusFirstTrees_fatPositiveNodeEnvelope_le
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i)
        (E : Finset (Fin q)) (P η ε u Cext d A : ℝ)
        (hCext : 0 ≤ Cext) (hA : 1 ≤ A)
        (hwhiteCost : ∀ i, whiteExternal i + Real.sqrt C ≤
          Real.sqrt (1 + u ^ 2) + Cext * Real.sqrt d)
        (hblackOrdinary : ∀ i, i ∉ E → blackExternal i + Real.sqrt C ≤
          1 + Cext * Real.sqrt d)
        (hblackExceptional : ∀ i, i ∈ E → blackExternal i + Real.sqrt C ≤ A)
        (hcount : (E.card : ℝ) ≤ η * (2 * q))
        (coefficient determinant : ℂ)
        (hcoefficient : ‖coefficient‖ ≤ Real.exp (ε * (2 * q)))
        (hdeterminant : Real.exp ((P - η) * q) ≤ ‖determinant‖),
        ‖coefficient / determinant‖ *
            torusFirstStepPartialWickContractionSum D Γ τ black white
              whiteExternal blackExternal ≤
          Real.exp ((-(P - η) / 2 + ε + (u ^ 2 / 2 + Cext * Real.sqrt d) +
            η * Real.log A) * (2 * q))
```

* The full-support determinant gain is `hdeterminant`, and the exceptional-form count is
  `hcount`; these are the corresponding conclusions supplied by the torus entropy-patch node.
* The external occurrence bounds split into ordinary and exceptional black factors.
* Conclusion: after the determinant denominator, the positive one-node envelope obeys the
  source exponential fat envelope.
* Source: Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
