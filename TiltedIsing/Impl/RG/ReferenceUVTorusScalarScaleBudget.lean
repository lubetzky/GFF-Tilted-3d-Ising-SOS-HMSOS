-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFourSourceShellSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarOrderSeries
import Mathlib.Tactic

/-! # Scale budgets for the actual smoothed quadratic scalar -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The uniform joint shell budget supplies the four-source trace
input to the scalar derivative identity. Together with the free bubble estimate it bounds the
smoothed two-source series by a constant times (2^{-2h}). -/
theorem referenceUV_torusSmoothedScalarSeries_le_of_jointMassBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
    (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ ε ρ C C₀ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hpotential : ∀ z, ‖v z‖ ≤ C₀)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (γ B K E : ℝ≥0∞)
    (hEdge : ∀ (k : ℤ), 0 < k → k ≤ M → ∀ ω,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-k)))
    (hN : ∀ (k : ℤ) (m : ℕ), h < k → k+(m : ℤ) = h+(n : ℤ) →
      referenceUV_uvNormScale k * referenceUV_uvJointMass γ
        (referenceUV_sourceFugacity ρ k) (referenceUV_torusSteinerInputMass L hL v M k m κ
          (referenceUV_fermionFugacity ε k)) ≤ B)
    (hCbudget : ENNReal.ofReal (C/1000)*B ≤ 1)
    (hbudget : (1/32 : ℝ≥0∞)*B+ENNReal.ofReal (C/1000)*B^2/2 ≤ ENNReal.ofReal ρ^4*K)
    (hFree : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤
        E * referenceUV_uvNormScale h) :
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    let U := 4*E + γ*(576*ENNReal.ofReal C₀*V*K)
    γ*64*(2*U) ≤ 1/2 →
    (∑' r, γ^r * referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤
      (2*U)*referenceUV_uvNormScale h := by
  intro V U hU
  let τ := referenceUV_uvNormScale h
  have hτ : τ ≤ 1 := by
    unfold τ referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hTrace := referenceUV_torusFourSourceSeries_le_of_shellBudget L hL M v hv κ ρ hρ γ K h (h+(n : ℤ))
    (by
      intro k m hk hm
      let N := referenceUV_uvNormScale k * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
        (referenceUV_torusSteinerInputMass L hL v M k m κ (referenceUV_fermionFugacity ε k))
      have hNB : N ≤ B := hN k m hk hm
      have hNB' : ENNReal.ofReal (C/1000)*N ≤ 1 :=
        (mul_le_mul' le_rfl hNB).trans hCbudget
      have hk₀ : 0 < k := hh.trans_lt hk
      have hmM : k+(m : ℤ) ≤ M := hm.le.trans hM
      have H := referenceUV_torusNormalizedShell_scalar_le L hL hL₁ M k hk₀.le m hmM v hv
        κ ε ρ C hκ hε hC hsmall (hEdge k hk₀ (by omega)) γ 4 1 hNB'
      refine H.trans (le_trans ?_ hbudget)
      change (1/32 : ℝ≥0∞)*N+ENNReal.ofReal (C/1000)*N^2/2 ≤ _
      simp only [div_eq_mul_inv]
      exact add_le_add (mul_le_mul' le_rfl hNB)
        (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hNB 2)) le_rfl)) n h le_rfl rfl
  have hTrace' : (∑' r, γ^r * referenceUV_torusFourSourceOrderMass r L hL M h n v κ) ≤ K*τ :=
    hTrace.trans_eq (mul_comm _ _)
  have hEq : 4*(E*τ) + γ*(576*ENNReal.ofReal C₀*V*(K*τ)) = U*τ := by unfold U; ring
  have hSmall : γ*64*(2*(U*τ)) ≤ 1/2 := by
    have he : 2*(U*τ) ≤ 2*U := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right' hτ
    exact (mul_le_mul' le_rfl he).trans hU
  have H := referenceUV_torusSmoothedScalarOrderSeries_le_of_fourSourceMass L hL M h n hM v hv hev
    C₀ hC₀ hpotential κ hκ γ (E*τ) (K*τ) hFree hTrace'
  dsimp only at H
  change γ*64*(2*(4*(E*τ)+γ*(576*ENNReal.ofReal C₀*V*(K*τ)))) ≤ 1/2 → _ at H
  rw [hEq] at H
  exact (H hSmall).trans_eq (by rw [mul_assoc])

end TiltedIsing.Impl.RG
