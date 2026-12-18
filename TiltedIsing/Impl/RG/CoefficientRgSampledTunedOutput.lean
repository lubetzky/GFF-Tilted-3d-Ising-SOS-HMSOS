-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector

/-! # The tuned output on the sampled matched-flow carrier -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Lozenge

/-- The counterpart of `CoefficientRgTunedOutput`. The matched member
uses the sampled recursion, and its displayed dispersion agrees everywhere.
The exterior order is supplied by the member. The zero set and deviation
are the fixed-zero tuning clauses of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
@[expose] def CoefficientRgSampledTunedOutput (F : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (ρ : OpenDensitySimplex) (C₀ c₀ C₁ : ℝ)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup) : Prop :=
  (∃ (D : AdaptedInfraredCutoffData)
      (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ),
      (∀ k, D.shell.D k = physicalDressedDispersion P k) ∧
      ∃ order : LinearOrder FieldOccurrence,
        let _ := order
        O.IsMatchedFlowMember MP F β hβ ξ hξ w) ∧
  (∀ k ∈ momentumSquare, physicalDressedDispersion P k = 0 ↔
    k = coefficientRgOrientedFermiMomentum ρ ∨ k = -coefficientRgOrientedFermiMomentum ρ) ∧
  ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
    coefficientRgLiquidWeightRatioDistance w ρ +
      CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
    C₁ * coefficientRgMovingScale C₀ c₀ β

/-- The common last-mode rates dominate the tuning rates. The same
sampled output stays eligible at those rates. -/
theorem CoefficientRgSampledTunedOutput.at_lastModeRates
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    {MP : CoefficientRgMatchedFlowParameters} {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ}
    {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup}
    (h : CoefficientRgSampledTunedOutput F β hβ ξ hξ MP ρ C₀ c₀ C₁ w P)
    (hβ₀ : 0 ≤ β) (hC₁ : 0 ≤ C₁) :
    CoefficientRgSampledTunedOutput F β hβ ξ hξ MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P := by
  have hPower : 0 ≤ Real.rpow β (2 / 5 : ℝ) := Real.rpow_nonneg hβ₀ _
  have hExp : Real.exp (-c₀ * Real.rpow β (2 / 5 : ℝ)) ≤
      Real.exp (-min c₀ MP.cd * Real.rpow β (2 / 5 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hPower
  have hRate : coefficientRgMovingScale C₀ c₀ β ≤
      coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β := by
    unfold coefficientRgMovingScale
    exact mul_le_mul (le_max_left _ _) hExp (Real.exp_pos _).le
      (MP.Cd_pos.le.trans (le_max_right _ _))
  exact ⟨h.1, h.2.1, fun j hj k hk => (h.2.2 j hj k hk).trans
    (mul_le_mul_of_nonneg_left hRate hC₁)⟩

end TiltedIsing.Impl.RG
