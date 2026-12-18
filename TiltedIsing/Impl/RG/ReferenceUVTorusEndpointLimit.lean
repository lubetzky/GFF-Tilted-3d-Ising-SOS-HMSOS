-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointCoefficients
public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import Mathlib.Tactic

/-! # Weighted continuum coefficient limits at the UV endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The actual positive-fermion coefficients have cutoff limits
as weighted vector measures, in the same collision-compatible
chart and with both coupling and degree decay. -/
theorem referenceUV_torusEndpointCoefficient_limit
    {f q : ℕ} (hf : 2 ≤ f ∧ Even f)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hAbs : ∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ 0)
      (referenceUV_torusSteinerInputMass L hL v N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N : ℕ,
      referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N v κ ε ρ γ ≤
        2*B*(3/4 : ℝ≥0∞)^N)
    (r : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) :
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    let W (N : ℕ) := referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N j
    let U := (γ^r*(ENNReal.ofReal ρ)^q*(ENNReal.ofReal ε⁻¹)^f)⁻¹
    ∃ μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ,
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation) ≤ (B+2*B*(1-3/4 : ℝ≥0∞)⁻¹)*U ∧
      ∀ N, (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ-W N).variation) ≤
        (2*B*U)*(3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹ := by
  intro j W U
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  let a := γ^r*(ENNReal.ofReal ρ)^q*(ENNReal.ofReal ε⁻¹)^f
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hγ)
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hρ)))) (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
  have hat : a ≠ ⊤ := by unfold a; finiteness
  have hU : U ≠ ⊤ := by change a⁻¹ ≠ ⊤; simpa using ha
  have hsource : referenceUV_sourceFugacity ρ 0 = ENNReal.ofReal ρ := by
    simp [referenceUV_sourceFugacity]
  have hfield : ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f) = (ENNReal.ofReal ε⁻¹)^f := by
    unfold referenceUV_fermionFugacity
    rw [zpow_zero, Real.sqrt_one, one_div, ENNReal.ofReal_pow (show 0 ≤ ε⁻¹ by positivity)]
  have hA (N : ℕ) : a*(∫⁻ x, w x ∂(W N).variation) ≤ B := by
    have H := referenceUV_torusEndpointCoefficient_weightedVariation_le hf L hL v N N r κ ε ρ γ B (hAbs N) χ α
    dsimp only at H
    rw [hsource, hfield] at H
    exact H
  have hStep (N : ℕ) : (∫⁻ x, w x ∂(W (N+1)-W N).variation) ≤ (2*B*U)*(3/4 : ℝ≥0∞)^N := by
    have hcarrier : W N = referenceUV_torusCoefficient (r := r) L hL v χ α (N+1) 0 N j := by
      unfold W
      exact referenceUV_torusCoefficient_eq_of_ambient L hL v χ α N (N+1) 0 N (by simp)
        (by simp [Nat.cast_add]) j
    have H := referenceUV_torusEndpointCoefficient_weightedDifference_le hf L hL v (N+1) (N+1) N r κ ε ρ γ
      (2*B*(3/4 : ℝ≥0∞)^N) (hΔ N) χ α
    dsimp only at H
    rw [hsource, hfield, ← hcarrier] at H
    have h := mul_le_mul' (le_rfl (a := U)) H
    rw [← mul_assoc, show U*a = 1 from ENNReal.inv_mul_cancel ha hat, one_mul] at h
    exact h.trans_eq (by ac_rfl)
  obtain ⟨μ,hμ⟩ := referenceUV_weightedCoefficient_limit_of_cutoff_increments W w
    (referenceUV_torusSteinerWeight_one_le L κ hκ) (2*B*U) (3/4 : ℝ≥0∞)
    (by finiteness) (by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]) hStep
  refine ⟨μ, ?_, hμ⟩
  have hW : (∫⁻ x, w x ∂(W 0).variation) ≤ B*U := by
    have h := mul_le_mul' (le_rfl (a := U)) (hA 0)
    rw [← mul_assoc, show U*a = 1 from ENNReal.inv_mul_cancel ha hat, one_mul] at h
    exact h.trans_eq (mul_comm _ _)
  have hsum : (∫⁻ x, w x ∂μ.variation) ≤
      (∫⁻ x, w x ∂(μ-W 0).variation)+(∫⁻ x, w x ∂(W 0).variation) := by
    have h := lintegral_mono' (μ := ((μ-W 0)+W 0).variation)
      (ν := (μ-W 0).variation+(W 0).variation) VectorMeasure.variation_add_le (le_rfl (a := w))
    rw [sub_add_cancel, lintegral_add_measure] at h
    exact h
  refine hsum.trans ((add_le_add (hμ 0) hW).trans_eq ?_)
  rw [pow_zero, mul_one]
  ring

end TiltedIsing.Impl.RG
