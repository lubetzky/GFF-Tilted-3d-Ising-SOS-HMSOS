-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedScalarShell
import Mathlib.Tactic

/-! # Removing the scalar scale and source weights -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem scalar_scale_ratio (ρ : ℝ) (hρ : 0 < ρ) (h : ℤ) (q : ℕ) :
    (referenceUV_uvNormScale h * referenceUV_sourceFugacity ρ h ^ q) *
      ENNReal.ofReal (ρ⁻¹^q * (2 : ℝ)^((2-(q:ℤ))*h)) = 1 := by
  let a : ℝ := (2 : ℝ)^h
  have ha : 0 < a := by dsimp [a]; positivity
  have hτ : (2 : ℝ)^(-2*h) = a⁻¹^2 := by
    rw [show -2*h = -(h*2) by ring, zpow_neg, zpow_mul, zpow_ofNat, inv_pow]
  have he : (2 : ℝ)^((2-(q:ℤ))*h) = a^2*(a^q)⁻¹ := by
    rw [show (2-(q:ℤ))*h = h*2-h*(q:ℤ) by ring,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul, zpow_mul,
      zpow_ofNat, zpow_natCast, div_eq_mul_inv]
  unfold referenceUV_uvNormScale referenceUV_sourceFugacity
  rw [hτ, he, ← ENNReal.ofReal_pow (mul_nonneg hρ.le ha.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  congr 1
  rw [mul_pow, inv_pow]
  field_simp
  rw [← mul_pow, mul_one_div_cancel hρ.ne', one_pow]

/-- The normalized scalar bound implies the physical increment
bound, including the explicit dependence on the number of sources. -/
theorem referenceUV_uvScalarSeries_le_of_normalizedMass
    {q : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ) (γ : ℝ≥0∞)
    (h : ℤ) (ρ : ℝ) (hρ : 0 < ρ) (B : ℝ≥0∞)
    (W : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hB : referenceUV_uvScalarMass L κ γ (referenceUV_sourceFugacity ρ h) h W ≤ B) :
    (∑' r, γ^r * ∑ χ, ∑ α, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r χ α).variation) ≤
      ENNReal.ofReal (ρ⁻¹^q*(2 : ℝ)^((2-(q:ℤ))*h)) * B := by
  let τ := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let b := ENNReal.ofReal (ρ⁻¹^q*(2 : ℝ)^((2-(q:ℤ))*h))
  let D (r : ℕ) := ∑ χ, ∑ α, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r χ α).variation
  have hi : (τ*ζ^q) * (∑' r, γ^r*D r) = referenceUV_uvScalarMass L κ γ ζ h W := by
    unfold referenceUV_uvScalarMass
    rw [mul_assoc, ← ENNReal.tsum_mul_left]
    apply congrArg (τ * ·)
    apply tsum_congr
    intro r
    change ζ^q*(γ^r*D r) = γ^r*ζ^q*D r
    ac_rfl
  have hc : b*(τ*ζ^q) = 1 := by
    rw [mul_comm]
    exact scalar_scale_ratio ρ hρ h q
  change (∑' r, γ^r*D r) ≤ b*B
  calc
    _ = b*((τ*ζ^q)*(∑' r, γ^r*D r)) := by rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (hi.trans_le hB)

/-- The actual scalar shell increment in physical units, at every
positive source order and with the same uniform shell budget. -/
theorem referenceUV_torusScalarIncrementSeries_le_of_jointBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ)
    (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ x, referenceUV_torusShellEdgeMass L hL M h ω κ x ∂volume) ≤
      ENNReal.ofReal (C*(2 : ℝ)^(-h))) (γ B D : ℝ≥0∞)
    (hN : referenceUV_uvNormScale h * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
      (referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)) ≤ B)
    (hB : ENNReal.ofReal (C/1000)*B ≤ 1)
    (hD : (1/32 : ℝ≥0∞)*B+ENNReal.ofReal (C/1000)*B^2/2 ≤ D)
    (q : ℕ) (j : Fin q) :
    (∑' r, γ^r*∑ χ : Fin q → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)).variation) ≤
      ENNReal.ofReal (ρ⁻¹^q*(2 : ℝ)^((2-(q:ℤ))*h))*D := by
  have hsmall' := (mul_le_mul' (le_rfl (a := ENNReal.ofReal (C/1000))) hN).trans hB
  have H := referenceUV_torusNormalizedShell_scalar_le L hL hL₁ M h hh n hM v hv
    κ ε ρ C hκ hε hC hsmall hEdge γ q j hsmall'
  refine referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ h ρ hρ D _ (H.trans ?_)
  apply le_trans _ hD
  simp only [div_eq_mul_inv]
  exact add_le_add (mul_le_mul' le_rfl hN)
    (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hN 2)) le_rfl)

end TiltedIsing.Impl.RG
