-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagCurvatureEndpointPrice
public import TiltedIsing.Impl.RG.DensityShortLagUnitExhaustion
public import TiltedIsing.Impl.RG.DensityCurvatureComparison

import TiltedIsing.Impl.RG.DensityShortLagFixedPriceLinear
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

/-- The positive-birth exhaustion transports the tagged curvature estimate
to production with the actual ordinary endpoint price. -/
theorem physical_unitMatrix_curvatureBound_of_endpointActivity
    (AD : AdaptedInfraredCutoffData) :
    let D := physicalKernelChart AD false
    ∀ (Z Y : Item5PrescribedExpansion D)
      {κ κ₀ τ b ε B₀ ρ Cend Cz c₁ cΓ M C δ Q d s : ℝ} {a : ℕ → ℝ} {j : ℕ},
      0 < κ → κ ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose →
      0 ≤ τ → κ + 12 * τ ≤ κ₀ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
      1 ≤ b → 1 ≤ B₀ → 0 < c₁ → 0 < cΓ → 0 ≤ M → 0 < ρ →
      0 ≤ δ → δ ≤ ε → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      0 ≤ C → 0 ≤ Q → 0 ≤ d → 0 ≤ s →
      Item5FiniteUnitBound D κ₀ ρ Cend Cz 1 c₁ cΓ M κ τ b (2 * b) ε C →
      (∀ m, ∃ E ET S ST, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D κ₀ ρ Cend Cz 1 c₁ cΓ M κ τ b ε B₀ m E ET S ST) →
      Z.withoutSources.Admissible κ₀ (2 * b) ρ Cend Cz 1 c₁ cΓ M δ 0 j →
      Y.withoutSources.Admissible κ₀ (2 * b) ρ Cend Cz 1 c₁ cΓ M δ 0 j →
      Z.withoutSources.DifferenceBudget Y.withoutSources κ₀ (2 * b) ρ c₁ cΓ M 0 0 a j →
      Z.ordinary = Y.ordinary → Z.history = Y.history → Z.outgoing = Y.outgoing →
      Z.withoutSources.OrdinaryEndpointBudget κ₀ (2 * b) j Set.univ (Q * d) →
      Y.withoutSources.OrdinaryEndpointBudget κ₀ (2 * b) j Set.univ (Q * d) →
      (∀ t ≤ j, a t ≤ s * decay (1 / 8) ^ t) →
      ∀ k ≤ j, 0 < k → ∀ e v w v' w',
        ‖Y.unitMatrix j k e (v', w') (v, w) - Z.unitMatrix j k e (v', w') (v, w)‖ ≤
          (C * s * Q / (1 - decay (1 / 8))) * d * memory (1 / 4) j k * decay (1 / 8) ^ j := by
  intro D Z Y κ κ₀ τ b ε B₀ ρ Cend Cz c₁ cΓ M C δ Q d s a j
    hκ hRate hτ hWide hLine hb hB₀ h₁ hΓ hM hρ hδ hδε hDegree hC hQ hd hs
    hFinite hPred hZ hY hPair hOrd hHist hOut hZE hYE hActivity k hk hk₀ e v w v' w'
  have hValid (t : ℕ) : D.sampler.Valid D.shell (t + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (t + 1)
  have hbb : b ≤ 2 * b := by linarith only [hb]
  have hLimit (P : Item5PrescribedExpansion D)
      (hP : P.withoutSources.Admissible κ₀ (2 * b) ρ Cend Cz 1 c₁ cΓ M δ 0 j) :=
    physical_tendsto_unit_of_commonPredecessors_at_pos_birth AD P hκ hRate hτ hWide hLine
      hb hB₀ h₁ hΓ hM hρ hδ hδε hDegree hP hPred j le_rfl k hk₀ e v w v' w'
  have hZLim := hLimit Z hZ
  have hYLim := hLimit Y hY
  rw [← Z.withoutSources_unitMatrix] at hZLim ⊢
  rw [← Y.withoutSources_unitMatrix] at hYLim ⊢
  have hUnit := norm_unitMatrix_sub_le_of_fixedPriceCurvatureEndpointBudget
    Z.withoutSources Y.withoutSources hFinite hValid hτ hWide hLine hbb hδ hδε (mul_nonneg hQ hd)
    hk e v w v' w' hZ hY hPair hOrd hHist hOut hZE hYE
    (hZLim.congr fun F => (Z.withoutSources_finiteUnit F j k e v w v' w').symm)
    (hYLim.congr fun F => (Y.withoutSources_finiteUnit F j k e v w v' w').symm)
  refine (Z.withoutSources.norm_unitMatrix_sub_le_eighthRate_of_pairingActivity
    Y.withoutSources e v w v' w' hC (mul_nonneg hQ hd) hs hActivity hUnit).trans_eq ?_
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
