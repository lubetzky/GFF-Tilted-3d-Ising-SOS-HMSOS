-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTraceDifferenceScale
public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import Mathlib.Tactic

/-! # The exceptional terms of the cutoff-difference norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The three degrees removed from the irrelevant norm. -/
@[expose] noncomputable def referenceUV_uvDangerousJointMass
    (γ ζ : ℝ≥0∞) (m : ℕ → ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' r, γ^r*m r 0 2)+(∑' r, γ^r*m r 0 4)+ ∑' r, γ^r*ζ*m r 1 2

/-- The three signed difference series bound the normalized
exceptional part of the actual cutoff norm. -/
theorem referenceUV_torusDangerousDifferenceMass_le_of_series
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ) (hh : 0 ≤ h)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ B₂ B₄ B₃ : ℝ≥0∞)
    (h₂ : (∑' r, γ^r*referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ (0 : Fin 2)) ≤ B₂)
    (h₄ : (∑' r, γ^r*referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ (0 : Fin 4)) ≤ B₄)
    (h₃ : (∑' r, γ^r*referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ) ≤ B₃) :
    let s := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let m := referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ (referenceUV_fermionFugacity ε h)
    s*referenceUV_uvDangerousJointMass γ ζ m ≤
      ENNReal.ofReal (ε⁻¹^2)*B₂+ENNReal.ofReal (ε⁻¹^4)*B₄+ENNReal.ofReal (ρ*ε⁻¹^2)*B₃ := by
  classical
  intro s ζ m
  let A := referenceUV_fermionFugacity ε h
  let W₂ (r : ℕ) := referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ (0 : Fin 2)
  let W₄ (r : ℕ) := referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ (0 : Fin 4)
  let W₃ (r : ℕ) := referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ
  let Z := ENNReal.ofReal ((2 : ℝ)^(-h))
  have hZ : Z ≤ 1 := by
    unfold Z
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hW₂ (r : ℕ) : m r 0 2 = ENNReal.ofReal (A^2)*W₂ r := by
    unfold m W₂ referenceUV_torusSteinerInputDifferenceMass referenceUV_torusNoSourceDifferenceOrderMass
    rw [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    simp only [Fintype.sum_unique]
    rfl
  have hW₄ (r : ℕ) : m r 0 4 = ENNReal.ofReal (A^4)*W₄ r := by
    unfold m W₄ referenceUV_torusSteinerInputDifferenceMass referenceUV_torusNoSourceDifferenceOrderMass
    rw [dite_eq_left (by decide : 2 ≤ (4 : ℕ) ∧ Even (4 : ℕ))]
    simp only [Fintype.sum_unique]
    rfl
  have hW₃ (r : ℕ) : m r 1 2 = ENNReal.ofReal (A^2)*W₃ r := by
    unfold m W₃ referenceUV_torusSteinerInputDifferenceMass referenceUV_torusOneSourceDifferenceOrderMass
    rw [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    apply congrArg (ENNReal.ofReal (A^2) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    haveI : Nonempty (Fin (r+1)) := ⟨⟨0,Nat.zero_lt_succ r⟩⟩
    exact referenceUV_torusCoefficientDifference_steinerMass_reanchor (r := r)
      L hL v hv χ α M h n p κ (.inl 0) (.inr 0)
  obtain ⟨H₂,H₄,H₃⟩ := referenceUV_normalized_danger_factors h ε ρ hε hρ
  change s*ENNReal.ofReal (A^2) = ENNReal.ofReal (ε⁻¹^2)*Z at H₂
  change s*ENNReal.ofReal (A^4) = ENNReal.ofReal (ε⁻¹^4) at H₄
  change s*ζ*ENNReal.ofReal (A^2) = ENNReal.ofReal (ρ*ε⁻¹^2) at H₃
  have b₂ : s*(∑' r, γ^r*m r 0 2) ≤ ENNReal.ofReal (ε⁻¹^2)*B₂ := by
    simp_rw [hW₂, show ∀ r, γ^r*(ENNReal.ofReal (A^2)*W₂ r) = ENNReal.ofReal (A^2)*(γ^r*W₂ r) by
      intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, H₂, mul_assoc]
    exact mul_le_mul' le_rfl ((mul_le_mul' hZ h₂).trans_eq (one_mul _))
  have b₄ : s*(∑' r, γ^r*m r 0 4) ≤ ENNReal.ofReal (ε⁻¹^4)*B₄ := by
    simp_rw [hW₄, show ∀ r, γ^r*(ENNReal.ofReal (A^4)*W₄ r) = ENNReal.ofReal (A^4)*(γ^r*W₄ r) by
      intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, H₄]
    exact mul_le_mul' le_rfl h₄
  have b₃ : s*(∑' r, γ^r*ζ*m r 1 2) ≤ ENNReal.ofReal (ρ*ε⁻¹^2)*B₃ := by
    simp_rw [hW₃, show ∀ r, γ^r*ζ*(ENNReal.ofReal (A^2)*W₃ r) =
        (ζ*ENNReal.ofReal (A^2))*(γ^r*W₃ r) by intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc s, H₃]
    exact mul_le_mul' le_rfl h₃
  unfold referenceUV_uvDangerousJointMass
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add b₂ b₄) b₃

end TiltedIsing.Impl.RG
