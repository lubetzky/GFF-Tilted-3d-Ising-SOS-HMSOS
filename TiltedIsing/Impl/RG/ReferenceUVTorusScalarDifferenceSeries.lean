-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDerivativeDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusFreeScalarMass
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Summing the actual two-source cutoff differences -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The trace input to the scalar cutoff difference, with its
opposite-chirality multidegree and surviving source frame. -/
@[expose] noncomputable def referenceUV_torusScalarTraceDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool,
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun j : Fin 2 => decide (j = 0)) i
    let j : Fin 0 ⊕ Fin 2 := .inr 1
    let Z (n : ℕ) := referenceUV_torusCoefficientMultidegree (r := r) L hL v χ'
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (referenceUV_keepSourcePair j)
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(Z n-Z p).variation

/-- The smoothed scalar difference is bounded across the coupling
disc using the free difference, the four-source trace difference,
and the two undifferenced two-source mass budgets. -/
theorem referenceUV_torusSmoothedScalarDifferenceSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T A A' : ℝ≥0∞)
    (hB : referenceUV_torusSmoothedScalarDifferenceOrderMass 0 L hL M h n p v hv κ ≤ B)
    (hT : (∑' r, γ^r * referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ) ≤ T)
    (hA : (∑' r, γ^r * referenceUV_torusSmoothedScalarOrderMass r L hL M h p v hv κ) ≤ A)
    (hA' : (∑' r, γ^r * referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ A') :
    let V := ∫⁻ x, referenceUV_torusScalarEdgeWeight L κ x ∂(volume.withDensityᵥ v).variation
    let U := B + γ*(9*ENNReal.ofReal C*V*T)
    γ*64*(A + A') ≤ 1/2 →
    (∑' r, γ^r * referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h n p v hv κ) ≤ 2*U := by
  classical
  intro V U hsmall
  let d (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
  let y (n k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
  let z (r : ℕ) := referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ
  let D := 9*ENNReal.ofReal C*V
  have ht : (∑' r, γ^r * (D*z r)) ≤ D*T := by
    simp_rw [show ∀ r, γ^r * (D*z r) = D*(γ^r*z r) by intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hT
  have hhalf (P : ℝ≥0∞) : (1/2 : ℝ≥0∞)*(2*P) = P := by
    rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hb : U + γ*64*((2*U)*A' + A*(2*U)) ≤ 2*U := by
    have he : γ*64*((2*U)*A' + A*(2*U)) = (γ*64*(A+A'))*(2*U) := by ring
    exact (add_le_add_right ((he.le.trans (mul_le_mul' hsmall le_rfl)).trans_eq (hhalf U)) U).trans_eq
      (two_mul U).symm
  refine referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence d (y p) (y n)
    (fun r => D*z r) γ 64 B (D*T) A A' (2*U) hB ht hA hA' hb ?_
  intro r
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let E := ∑ k ∈ Finset.range (r+1), (d k*y n (r-k)+y p k*d (r-k))
  let w := referenceUV_torusScalarEdgeWeight L κ
  let Δ (χ : Fin 2 → Bool) := referenceUV_torusSmoothedScalarCoefficient (r+1) L hL M h n v hv χ j -
    referenceUV_torusSmoothedScalarCoefficient (r+1) L hL M h p v hv χ j
  let zχ (χ : Fin 2 → Bool) :=
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun j : Fin 2 => decide (j = 0)) i
    let μ (n : ℕ) := referenceUV_torusCoefficientMultidegree (r := r) L hL v χ'
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (referenceUV_keepSourcePair j)
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(μ n-μ p).variation
  have hχ (χ : Fin 2 → Bool) : (∫⁻ x, w x ∂(Δ χ).variation) ≤ D*zχ χ+16*E := by
    let qpos := (Finset.univ.filter fun i => χ i = true).card
    let qneg := (Finset.univ.filter fun i => χ i = false).card
    let a := (2 : ℕ).choose qpos
    have hp : qpos ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn : qneg ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hapos : 1 ≤ a := Nat.choose_pos hp
    have ha : a ≤ 4 := Nat.choose_le_two_pow _ _
    have h₁ : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞)*(a : ℝ≥0∞) :=
      (one_mul (1 : ℝ≥0∞)).ge.trans (mul_le_mul' (by exact_mod_cast (show 1 ≤ r+1 by omega))
        (by exact_mod_cast hapos))
    have h₂ : ENNReal.ofReal ((qpos+1 : ℝ)*(qneg+1 : ℝ)*C) ≤ 9*ENNReal.ofReal C := by
      have hpos : (qpos : ℝ) + 1 ≤ 3 := by exact_mod_cast (show qpos+1 ≤ 3 by omega)
      have hneg : (qneg : ℝ) + 1 ≤ 3 := by exact_mod_cast (show qneg+1 ≤ 3 by omega)
      have hh : (qpos+1 : ℝ)*(qneg+1 : ℝ) ≤ 9 := calc
        _ ≤ (3 : ℝ)*3 := mul_le_mul hpos hneg (by positivity) (by norm_num)
        _ = _ := by norm_num
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh hC)).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num)
    have h₃ : (a : ℝ≥0∞)*4 ≤ 16 := calc
      _ ≤ (4 : ℝ≥0∞)*4 := mul_le_mul' (by exact_mod_cast ha) le_rfl
      _ = _ := by norm_num
    have H := referenceUV_torusTwoSource_smoothedDerivativeDifference_le
      r L hL M h n p ‹h+(n : ℤ) ≤ M› ‹h+(p : ℤ) ≤ M› v hv hev C hC hbound κ hκ χ j
    change (↑(r+1 : ℕ) : ℝ≥0∞)*a*(∫⁻ x, w x ∂(Δ χ).variation) ≤
      ENNReal.ofReal ((qpos+1 : ℝ)*(qneg+1 : ℝ)*C)*zχ χ*V + ((a : ℝ≥0∞)*4)*E at H
    refine (le_mul_of_one_le_left' h₁).trans (H.trans (add_le_add ?_ (mul_le_mul' h₃ le_rfl)))
    exact (mul_le_mul' (mul_le_mul' h₂ le_rfl) le_rfl).trans_eq (by unfold D; ac_rfl)
  change (∑ χ : Fin 2 → Bool, ∫⁻ x, w x ∂(Δ χ).variation) ≤ _
  calc
    _ ≤ ∑ χ : Fin 2 → Bool, (D*zχ χ+16*E) := Finset.sum_le_sum fun χ _ => hχ χ
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change D*z r + (∑ _χ : Fin 2 → Bool, 16*E) = _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat]
      have he : E = (∑ k ∈ Finset.range (r+1), d k*y n (r-k)) +
          ∑ k ∈ Finset.range (r+1), y p k*d (r-k) := Finset.sum_add_distrib
      rw [← mul_assoc (4 : ℝ≥0∞) (16 : ℝ≥0∞), show (4 : ℝ≥0∞)*16 = 64 by norm_num, he]

end TiltedIsing.Impl.RG
