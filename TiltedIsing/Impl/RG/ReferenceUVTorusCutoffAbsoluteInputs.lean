-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarScaleBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import Mathlib.Tactic

/-! # Absolute budgets used in the cutoff comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The full norm controls the marked-source series with its exact,
scale-independent marginal normalization. -/
theorem referenceUV_torusOneSourceSeries_le_of_jointMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ B : ℝ≥0∞)
    (hB : referenceUV_uvNormScale h*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
      (referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)) ≤ B) :
    (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h n v κ) ≤
      ENNReal.ofReal ((ρ*ε⁻¹^2)⁻¹)*B := by
  let s := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let A := referenceUV_fermionFugacity ε h
  let m := referenceUV_torusSteinerInputMass L hL v M h n κ A
  let W (r : ℕ) := referenceUV_torusOneSourceOrderMass r L hL M h n v κ
  let b := ρ*ε⁻¹^2
  have hm (r : ℕ) : m r 1 2 = ENNReal.ofReal (A^2)*W r := by
    classical
    unfold m W referenceUV_torusSteinerInputMass referenceUV_torusOneSourceOrderMass
    rw [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    apply congrArg (ENNReal.ofReal (A^2) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    haveI : Nonempty (Fin (r+1)) := ⟨⟨0,Nat.zero_lt_succ r⟩⟩
    exact referenceUV_torusCoefficient_steinerMass_reanchor (r := r) L hL v hv χ α M h n κ
      (.inl 0) (.inr 0)
  obtain ⟨_,_,hb⟩ := referenceUV_normalized_danger_factors h ε ρ hε hρ
  have h := referenceUV_uvJointMass_degreeSeries_le γ ζ m 1 2
  simp only [hm, pow_one] at h
  simp_rw [show ∀ r, γ^r*ζ*(ENNReal.ofReal (A^2)*W r) = (ζ*ENNReal.ofReal (A^2))*(γ^r*W r) by
    intro r; ac_rfl] at h
  rw [ENNReal.tsum_mul_left] at h
  have hW := (mul_le_mul' (le_rfl (a := s)) h).trans hB
  change s*ζ*ENNReal.ofReal (A^2) = ENNReal.ofReal b at hb
  rw [← mul_assoc, ← mul_assoc s, hb] at hW
  have he : ENNReal.ofReal b⁻¹ * ENNReal.ofReal b = 1 := by
    have hb₀ : 0 < b := by unfold b; positivity
    rw [mul_comm, ← ENNReal.ofReal_mul hb₀.le, mul_inv_cancel₀ hb₀.ne', ENNReal.ofReal_one]
  change (∑' r, γ^r*W r) ≤ ENNReal.ofReal b⁻¹*B
  calc
    _ = ENNReal.ofReal b⁻¹*(ENNReal.ofReal b*(∑' r, γ^r*W r)) := by rw [← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hW

/-- The scalar shell increment fits the input budget with the same reserve. -/
theorem referenceUV_scalarReservedIncrement_le (a B : ℝ≥0∞) (ha : a*B ≤ 1) :
    (1/32 : ℝ≥0∞)*B+a*B^2/2 ≤ B := by
  have h1 : (1/32 : ℝ≥0∞) ≤ 1/2 := by norm_num
  have h2 : a*B^2/2 ≤ (1/2 : ℝ≥0∞)*B := by
    rw [pow_two, ← mul_assoc, div_eq_mul_inv]
    calc
      _ ≤ (1 : ℝ≥0∞)*B*2⁻¹ := mul_le_mul' (mul_le_mul' ha le_rfl) le_rfl
      _ = _ := by rw [one_mul, one_div, mul_comm]
  have hhalf : (1/2 : ℝ≥0∞)+(1/2 : ℝ≥0∞) = 1 := by
    rw [← two_mul, one_div, mul_comm, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  calc
    _ ≤ (1/2 : ℝ≥0∞)*B+(1/2 : ℝ≥0∞)*B := add_le_add (mul_le_mul' h1 le_rfl) h2
    _ = _ := by rw [← add_mul, hhalf, one_mul]

/-- The uniform absolute norm supplies the four-source tail at
the matching cutoff and the absolute smoothed two-source budget. -/
theorem referenceUV_torusScalarAbsoluteInputs_of_jointMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
    (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h+(n:ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ ε ρ C C₀ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hpot : ∀ z, ‖v z‖ ≤ C₀)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (γ B V E : ℝ≥0∞) (hγ : γ ≤ 1)
    (hB : ENNReal.ofReal (C/1000)*B ≤ 1)
    (hV : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V)
    (hEdge : ∀ k : ℤ, 0 < k → k ≤ M → ∀ ω,
      (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤ ENNReal.ofReal (C*(2 : ℝ)^(-k)))
    (hN : ∀ (k : ℤ) (i : ℕ), h < k → k+(i:ℤ) = h+(n:ℤ) →
      referenceUV_uvNormScale k*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
        (referenceUV_torusSteinerInputMass L hL v M k i κ (referenceUV_fermionFugacity ε k)) ≤ B)
    (hFree : ∀ ω, (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
      ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤
        E*referenceUV_uvNormScale h) :
    let H := ENNReal.ofReal (ρ⁻¹^4)*B
    let Y := 2*(4*E+576*ENNReal.ofReal C₀*V*H)
    γ*128*Y ≤ 1/2 →
    (∑' r, γ^r*referenceUV_torusFourSourceOrderMass r L hL M h n v κ) ≤ referenceUV_uvNormScale h*H ∧
      (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y := by
  intro H Y hy
  have hρ' : ENNReal.ofReal ρ^4*ENNReal.ofReal (ρ⁻¹^4) = 1 := by
    rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      mul_inv_cancel₀ hρ.ne', one_pow, ENNReal.ofReal_one]
  have hD : (1/32 : ℝ≥0∞)*B+ENNReal.ofReal (C/1000)*B^2/2 ≤ ENNReal.ofReal ρ^4*H := by
    unfold H
    rw [← mul_assoc, hρ', one_mul]
    exact referenceUV_scalarReservedIncrement_le _ B hB
  have h₄ := referenceUV_torusFourSourceSeries_le_of_shellBudget L hL M v hv κ ρ hρ γ H h (h+(n:ℤ))
    (by
      intro k i hk he
      have hi : k+(i:ℤ) ≤ M := he.le.trans hM
      have hpos : 0 < k := hh.trans_lt hk
      have hN' := hN k i hk he
      have hB' := (mul_le_mul' (le_rfl (a := ENNReal.ofReal (C/1000))) hN').trans hB
      have S := referenceUV_torusNormalizedShell_scalar_le L hL hL₁ M k hpos.le i hi v hv
        κ ε ρ C hκ hε hC hsmall (hEdge k hpos (by omega)) γ 4 1 hB'
      refine S.trans (le_trans ?_ hD)
      simp only [div_eq_mul_inv]
      exact add_le_add (mul_le_mul' le_rfl hN')
        (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hN' 2)) le_rfl))
    n h le_rfl rfl
  let V₀ := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
  let Y₀ := 2*(4*E+γ*(576*ENNReal.ofReal C₀*V₀*H))
  have hY₀ : Y₀ ≤ Y := by
    unfold Y₀ Y
    have he : γ*(576*ENNReal.ofReal C₀*V₀*H) ≤ 576*ENNReal.ofReal C₀*V*H :=
      (mul_le_mul' hγ (mul_le_mul' (mul_le_mul' le_rfl hV) le_rfl)).trans_eq (one_mul _)
    exact mul_le_mul' le_rfl (add_le_add le_rfl he)
  have hs : γ*64*Y₀ ≤ 1/2 :=
    (mul_le_mul' (mul_le_mul' le_rfl (by norm_num : (64 : ℝ≥0∞) ≤ 128)) hY₀).trans hy
  have H' := referenceUV_torusSmoothedScalarSeries_le_of_jointMassBudget L hL hL₁ M h hh n hM
    v hv hev κ ε ρ C C₀ hκ hε hρ hC hC₀ hpot hsmall γ B H E hEdge hN hB hD hFree hs
  have ht : referenceUV_uvNormScale h ≤ 1 := by
    unfold referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  exact ⟨h₄, H'.trans ((mul_le_mul' hY₀ ht).trans_eq (mul_one _))⟩

end TiltedIsing.Impl.RG
