-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusDegreeSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
import Mathlib.Tactic

/-! # Reading the one-source gain in the scale-normalized norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The three-source quadratic trace factor in the scale norm. -/
theorem referenceUV_threeSourceQuadratic_scale_ratio
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (h : ℤ) :
    (referenceUV_uvNormScale h * referenceUV_sourceFugacity ρ h ^ 3 *
      ENNReal.ofReal (referenceUV_fermionFugacity ε h ^ 2)) *
        referenceUV_uvNormScale h = ENNReal.ofReal (ρ^3/ε^2) := by
  let a : ℝ := (2 : ℝ)^h
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : (2 : ℝ)^(-2*h) = a⁻¹^2 := by
    rw [show -2*h = -(h*2) by ring, zpow_neg, zpow_mul, zpow_ofNat, inv_pow]
  have hf : referenceUV_fermionFugacity ε h ^ 2 = a/ε^2 := by
    unfold referenceUV_fermionFugacity
    rw [div_pow, Real.sq_sqrt ha.le]
  unfold referenceUV_sourceFugacity referenceUV_uvNormScale
  rw [hf, hscale, ← ENNReal.ofReal_pow (mul_nonneg hρ.le ha.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The irrelevant norm at the same scale controls the entire
three-source quadratic trace series in the one-source derivative identity. -/
theorem referenceUV_torusThreeSourceQuadraticSeries_le_of_irrelevantMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ T : ℝ≥0∞)
    (hT : referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (referenceUV_torusSteinerInputMass L hL v M h n κ
        (referenceUV_fermionFugacity ε h)) ≤ ENNReal.ofReal (ρ^3/ε^2)*T) :
    (∑' r, γ^r * referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ) ≤
      referenceUV_uvNormScale h * T := by
  let s := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let A := ENNReal.ofReal (referenceUV_fermionFugacity ε h ^ 2)
  let U := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
  let W (r _q _f : ℕ) := referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ
  let b := s*ζ^3*A
  have hb : b ≠ 0 := by
    unfold b s ζ A referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    positivity
  have hbt : b ≠ ⊤ := by
    unfold b s ζ A referenceUV_uvNormScale referenceUV_sourceFugacity
    finiteness
  have hm (r : ℕ) : U r 3 2 = A*W r 3 2 := by
    classical
    unfold U referenceUV_torusSteinerInputMass
    rw [dif_pos (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    rfl
  have hi : referenceUV_uvIrrelevantPair 3 2 := by decide
  have H := (referenceUV_uvIrrelevantJointMass_scaledDegreeSeries_le γ ζ s A U W 3 2 hi hm).trans hT
  have hEq : ENNReal.ofReal (ρ^3/ε^2)*T = b*(s*T) := by
    rw [← referenceUV_threeSourceQuadratic_scale_ratio ε ρ hε hρ h, mul_assoc]
  have hc (x : ℝ≥0∞) : b⁻¹ * (b*x) = x := by rw [← mul_assoc, ENNReal.inv_mul_cancel hb hbt, one_mul]
  exact (hc _).ge.trans ((mul_le_mul' (show b⁻¹ ≤ b⁻¹ from le_rfl)
    (H.trans_eq hEq)).trans_eq (hc _))

/-- A bare-source constant works at every point of the UV flow. -/
theorem referenceUV_torusOneSourceOrderMass_zero_uniform :
    ∃ B : ℝ≥0, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
      (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ),
      referenceUV_torusOneSourceOrderMass 0 L hL M h n v κ ≤ (B : ℝ≥0∞) := by
  obtain ⟨B, hB⟩ := referenceUV_torusCoefficient_bareSource_summedNorm_uniform
  exact ⟨B, fun L _ hL M h n v κ => hB L hL κ v M h n (.inr 0)⟩

end TiltedIsing.Impl.RG
