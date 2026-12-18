-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCanonicalDegrees
import Mathlib.Tactic

/-! # Scale-dependent parameters in the torus UV shell bounds -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Fermion fugacity at scale (h). -/
@[expose] noncomputable def referenceUV_fermionFugacity (ε : ℝ) (h : ℤ) : ℝ :=
  Real.sqrt ((2 : ℝ)^h) / ε

/-- Source fugacity at scale (h). -/
@[expose] noncomputable def referenceUV_sourceFugacity (ρ : ℝ) (h : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ * (2 : ℝ)^h)

theorem referenceUV_fermionFugacity_pred (ε : ℝ) (h : ℤ) :
    referenceUV_fermionFugacity ε (h-1) =
      referenceUV_fermionFugacity ε h / Real.sqrt 2 := by
  unfold referenceUV_fermionFugacity
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, Real.sqrt_div (by positivity)]
  simp only [div_div, mul_comm]

theorem referenceUV_sourceFugacity_pred (ρ : ℝ) (h : ℤ) :
    referenceUV_sourceFugacity ρ (h-1) =
      referenceUV_sourceFugacity ρ h / 2 := by
  unfold referenceUV_sourceFugacity
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, ← mul_div_assoc,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- One uniform choice of the small fermion fugacity parameter
suffices for the numerical reserves of the irrelevant-norm, scalar increment and difference bounds. -/
theorem referenceUV_uvReserves_of_small (ε : ℝ) (hε : 0 < ε) (h : ℤ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    let A := referenceUV_fermionFugacity ε h
    let G := Real.sqrt (1000 * (2 : ℝ)^h)
    0 < A ∧ A/Real.sqrt 2 + 4*G ≤ A ∧ (A/Real.sqrt 2)/A + G/A ≤ 4/5 ∧
      ENNReal.ofReal (25*(G/A)^2) ≤ 1/32 := by
  intro A G
  have hA : 0 < A := by unfold A referenceUV_fermionFugacity; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hs : 0 < Real.sqrt ((2 : ℝ)^h) := by positivity
  have hratio : G/A = Real.sqrt 1000 * ε := by
    unfold G A referenceUV_fermionFugacity
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1000)]
    field_simp
  have hrt : (A/Real.sqrt 2)/A = (Real.sqrt 2)⁻¹ := by
    field_simp
  have hrt₁ : (Real.sqrt 2)⁻¹ ≤ (3/4 : ℝ) := by
    have ht : 0 < Real.sqrt 2 := by positivity
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h : (4/3 : ℝ) ≤ Real.sqrt 2 := by
      by_contra! h
      nlinarith only [ht, hs, mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt 2 + 4/3 by positivity)]
    exact (inv_le_comm₀ ht (by norm_num)).mpr (by norm_num; exact h)
  have hg : 0 ≤ G/A := div_nonneg hG hA.le
  have hr : G/A ≤ 1/64 := by rw [hratio]; exact hsmall
  refine ⟨hA, ?_, ?_, ?_⟩
  · have h : (A/Real.sqrt 2 + 4*G)/A ≤ 1 := by
      rw [add_div, mul_div_assoc, hrt]
      linarith only [hrt₁, hr]
    simpa only [one_mul] using (div_le_iff₀ hA).mp h
  · rw [hrt]
    linarith only [hrt₁, hr]
  · have H : 25*(G/A)^2 ≤ (1/32 : ℝ) := by
      have hx := pow_le_pow_left₀ hg hr 2
      linarith only [hx]
    have h := ENNReal.ofReal_le_ofReal H
    norm_num [ENNReal.ofReal_div_of_pos] at h ⊢
    exact h

/-- The factor (mu/Gamma) is bounded by a constant independent
of the ultraviolet shell scale when (h) is nonnegative. -/
theorem referenceUV_shellBranchingParameter_le (C : ℝ) (hC : 0 ≤ C) (h : ℤ) (hh : 0 ≤ h) :
    ENNReal.ofReal ((C * (2 : ℝ)^(-h))/(1000*(2 : ℝ)^h)) ≤ ENNReal.ofReal (C/1000) := by
  apply ENNReal.ofReal_le_ofReal
  have htwo : (1 : ℝ) ≤ (2 : ℝ)^h := one_le_zpow₀ (by norm_num) hh
  have hneg : (2 : ℝ)^(-h) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ htwo
  calc
    _ ≤ C/(1000*(2 : ℝ)^h) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa using mul_le_mul_of_nonneg_left hneg hC
    _ ≤ _ := div_le_div_of_nonneg_left hC (by norm_num) (by linarith)

/-- The overall degree-independent factor of the scale-dependent
fermion norm. -/
@[expose] noncomputable def referenceUV_uvNormScale (h : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ)^(-2*h))

theorem referenceUV_uvNormScale_pred (h : ℤ) :
    referenceUV_uvNormScale (h-1) = 4 * referenceUV_uvNormScale h := by
  unfold referenceUV_uvNormScale
  rw [show -2*(h-1) = -2*h+2 by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_mul (by positivity)]
  norm_num
  exact mul_comm _ _

/-- With the actual scale-dependent shell mass and Gram bound, the
branching factor absorbs exactly the normalization of the norm. -/
theorem referenceUV_shellBranchingParameter_eq_scaled (C : ℝ) (h : ℤ) :
    ENNReal.ofReal ((C * (2 : ℝ)^(-h))/(1000*(2 : ℝ)^h)) =
      ENNReal.ofReal (C/1000) * referenceUV_uvNormScale h := by
  unfold referenceUV_uvNormScale
  by_cases hC : 0 ≤ C
  · rw [← ENNReal.ofReal_mul (div_nonneg hC (by norm_num))]
    apply congrArg ENNReal.ofReal
    rw [show -2*h = -h + -h by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]
    have htwo : (2 : ℝ)^h ≠ 0 := by positivity
    field_simp
  · have h₁ : C/1000 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by norm_num)
    have h₂ : (C * (2 : ℝ)^(-h))/(1000*(2 : ℝ)^h) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity)
    rw [ENNReal.ofReal_of_nonpos h₁, ENNReal.ofReal_of_nonpos h₂, zero_mul]

end TiltedIsing.Impl.RG
