-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDerivativeMass
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # The actual smoothed scalar one-order recurrence -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The orderwise weighted mass of the four-source scalar. This is
the actual input of the two-source opposite-chirality trace. -/
@[expose] noncomputable def referenceUV_torusFourSourceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 4 → Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
    ∂(referenceUV_torusCoefficient (r := r) L hL v χ (Fin.elim0 : Fin 0 → Bool × Bool)
      M h n (.inr 1)).variation

/-- The scalar derivative identity gives a quadratic recurrence on the smoothed scalar's
actual order masses. The numerical coefficients here bound the
finite unnormalized chirality sums. -/
theorem referenceUV_torusSmoothedScalarOrderMass_succ_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂ρ.variation
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    y (r+1) ≤ 576 * ENNReal.ofReal C * referenceUV_torusFourSourceOrderMass r L hL M h n v κ * V +
      64 * ∑ k ∈ Finset.range (r+1), y k * y (r-k) := by
  classical
  intro ρ V y
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let w := referenceUV_torusScalarEdgeWeight L κ
  let T := referenceUV_torusFourSourceOrderMass r L hL M h n v κ
  let A := 144 * ENNReal.ofReal C * T * V
  let B := 16 * ∑ k ∈ Finset.range (r+1), y k * y (r-k)
  have hχ (χ : Fin 2 → Bool) :
      (∫⁻ z, w z ∂(referenceUV_torusSmoothedScalarCoefficient (r+1) L hL M h n v hv χ j).variation) ≤
        A + B := by
    let qpos := (Finset.univ.filter fun i => χ i = true).card
    let qneg := (Finset.univ.filter fun i => χ i = false).card
    let a := (2 : ℕ).choose qpos
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun a : Fin 2 => decide (a = 0)) i
    let U := referenceUV_torusCoefficient (r := r) L hL v χ' α M h n (.inr 1)
    let b := (4 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
    let Y := referenceUV_torusSmoothedScalarCoefficient (r+1) L hL M h n v hv χ j
    let yχ := ∫⁻ z, w z ∂Y.variation
    have hp : qpos ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn : qneg ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hapos : 1 ≤ a := Nat.choose_pos hp
    have ha : a ≤ 4 := Nat.choose_le_two_pow _ _
    have hb : b ≤ 16 := Nat.choose_le_two_pow _ _
    have Ha : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞) := by
      change (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞)
      exact (one_mul (1 : ℝ≥0∞)).ge.trans (mul_le_mul' (by exact_mod_cast (show 1 ≤ r+1 by omega))
        (by exact_mod_cast hapos))
    have hT : (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂U.variation) ≤ T :=
      Finset.single_le_sum (f := fun ψ : Fin 4 → Bool =>
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x
          ∂(referenceUV_torusCoefficient (r := r) L hL v ψ α M h n (.inr 1)).variation)
        (fun _ _ => bot_le) (Finset.mem_univ χ')
    have hTr : (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂((b : ℂ) • U).variation) ≤ 16*T := by
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
      change ((b : ℕ) : ℝ≥0∞) * (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂U.variation) ≤ _
      exact mul_le_mul' (by exact_mod_cast hb) hT
    have hC' : ENNReal.ofReal ((qpos+1 : ℝ)*(qneg+1 : ℝ)*C) ≤ 9 * ENNReal.ofReal C := by
      have hpos : (qpos : ℝ) + 1 ≤ 3 := by exact_mod_cast (show qpos+1 ≤ 3 by omega)
      have hneg : (qneg : ℝ) + 1 ≤ 3 := by exact_mod_cast (show qneg+1 ≤ 3 by omega)
      have hh : (qpos+1 : ℝ)*(qneg+1 : ℝ) ≤ 9 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 3-(qpos+1 : ℝ)) (by linarith : 0 ≤ 3-(qneg+1 : ℝ))]
      calc
        _ ≤ ENNReal.ofReal (9*C) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh hC)
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
    have H := referenceUV_torusTwoSource_smoothedDerivativeVariation_le
      r L hL M h n hM v hv hev C hC hbound κ hκ χ j
    dsimp only at H
    change (↑(r+1 : ℕ) : ℝ≥0∞) * a * yχ ≤
      (ENNReal.ofReal ((qpos+1 : ℝ)*(qneg+1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂((b : ℂ) • U).variation) * V +
      ((a : ℝ≥0∞) * 4) * ∑ k ∈ Finset.range (r+1), y k * y (r-k) at H
    have ht : (9 * ENNReal.ofReal C) * (16*T) * V = A := by
      unfold A
      rw [show (144 : ℝ≥0∞) = 9*16 by norm_num]
      ac_rfl
    refine (le_mul_of_one_le_left' Ha).trans (H.trans ?_)
    refine add_le_add ?_ ?_
    · exact (mul_le_mul' (mul_le_mul' hC' hTr) le_rfl).trans_eq ht
    · have h' : ((a : ℝ≥0∞) * 4) ≤ 16 := by
        calc
          _ ≤ (4 : ℝ≥0∞) * 4 := mul_le_mul' (by exact_mod_cast ha) le_rfl
          _ = _ := by norm_num
      exact mul_le_mul' h' le_rfl
  unfold y referenceUV_torusSmoothedScalarOrderMass
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, (A+B) := Finset.sum_le_sum fun χ _ => hχ χ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat, A, B, T, mul_add]
      change (4 : ℝ≥0∞)*(144*ENNReal.ofReal C*referenceUV_torusFourSourceOrderMass r L hL M h n v κ*V) +
        4*(16*_) = _
      rw [← mul_assoc (4 : ℝ≥0∞) (16 : ℝ≥0∞)]
      have H (x y z : ℝ≥0∞) : 4*(144*x*y*z) = (4*144)*x*y*z := by ac_rfl
      rw [H]
      norm_num <;> rfl

end TiltedIsing.Impl.RG
