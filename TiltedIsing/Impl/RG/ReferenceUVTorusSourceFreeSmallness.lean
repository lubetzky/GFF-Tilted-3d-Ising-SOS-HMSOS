-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # A full source-free scale norm with one power of the coupling -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Restricting the uniform joint budget to zero sources yields a
linear bound in any smaller coupling magnitude. The exact absence of
the zero-order vacuum coefficient permits the leftmost factor. -/
theorem referenceUV_torusSourceFreeJointMass_le_of_jointBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ ε ρ : ℝ) (γ R B : ℝ≥0∞)
    (hγ : γ ≤ R) (hR : R ≠ 0) (hRt : R ≠ ⊤)
    (hB : referenceUV_uvNormScale h * referenceUV_uvJointMass R (referenceUV_sourceFugacity ρ h)
      (referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)) ≤ B) :
    referenceUV_uvNormScale h * referenceUV_uvJointMass γ 0
      (referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)) ≤
        (γ*R⁻¹)*B := by
  classical
  let τ := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let m := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
  let N (r : ℕ) := ∑' f, m r 0 f
  have hzero : N 0 = 0 := by
    unfold N
    apply ENNReal.tsum_eq_zero.mpr
    intro f
    unfold m referenceUV_torusSteinerInputMass
    split_ifs <;> simp [referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]
  have hsource (r : ℕ) : (∑' q, ∑' f, γ^r*(0 : ℝ≥0∞)^q*m r q f) = γ^r*N r := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, ENNReal.tsum_mul_left]
      rfl
    · intro q hq
      simp [zero_pow hq]
  have hRsum : (∑' r, R^r*N r) ≤ referenceUV_uvJointMass R ζ m := by
    apply ENNReal.tsum_le_tsum
    intro r
    calc
      _ = ∑' f, R^r*ζ^0*m r 0 f := by
        simp only [pow_zero, mul_one, ENNReal.tsum_mul_left]
        rfl
      _ ≤ _ := ENNReal.le_tsum (f := fun q => ∑' f, R^r*ζ^q*m r q f) 0
  have hprod (r : ℕ) : γ^(r+1)*N (r+1) ≤ (γ*R⁻¹)*(R^(r+1)*N (r+1)) := by
    have hh : R⁻¹ * R = 1 := ENNReal.inv_mul_cancel hR hRt
    have he : (γ*R⁻¹)*(R^(r+1)*N (r+1)) = (γ*R^r)*N (r+1) := by
      rw [pow_succ' R]
      calc
        _ = (γ*R^r)*N (r+1)*(R⁻¹*R) := by ac_rfl
        _ = _ := by rw [hh, mul_one]
    rw [he, pow_succ' γ]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hγ _)) le_rfl
  change τ*referenceUV_uvJointMass γ 0 m ≤ _
  unfold referenceUV_uvJointMass
  simp_rw [hsource]
  rw [tsum_eq_zero_add' ENNReal.summable, hzero, mul_zero, zero_add]
  calc
    _ ≤ τ*(∑' r, (γ*R⁻¹)*(R^(r+1)*N (r+1))) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hprod)
    _ = (γ*R⁻¹)*(τ*(∑' r, R^(r+1)*N (r+1))) := by rw [ENNReal.tsum_mul_left]; ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply (mul_le_mul' (le_rfl (a := τ)) ?_).trans ((mul_le_mul' le_rfl hRsum).trans hB)
      conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
      exact le_add_left le_rfl

end TiltedIsing.Impl.RG
