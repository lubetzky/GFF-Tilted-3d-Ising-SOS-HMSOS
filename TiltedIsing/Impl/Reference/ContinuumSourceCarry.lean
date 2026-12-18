-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceMoment
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import Mathlib.Tactic

/-! # Uncontracted carry of a continuum one-source remainder -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The infrared weight for a one-source remainder with `2*k+2` fermions.
The bilinear has its local coefficient subtracted and its weight pays the
first moment. The other degrees pay the engineering factor `s^k`
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.32 [`lem:marked-source-comparison`]). -/
@[expose] noncomputable def continuumSourceRemainderWeight (κ s : ℝ) {k : ℕ}
    (x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ k) *
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => s • x i)) *
    (if k = 0 then ENNReal.ofReal (s * (‖x (.inl 0) - x (.inr 0)‖ +
      ‖x (.inl 1) - x (.inr 0)‖)) else 1)

/-- The dimensionless remainder weight is measurable in the ordered slots. -/
theorem continuumSourceRemainderWeight_measurable (κ s : ℝ) (k : ℕ) :
    Measurable (continuumSourceRemainderWeight κ s (k := k)) := by
  unfold continuumSourceRemainderWeight
  apply Measurable.mul
  · exact measurable_const.mul ((referenceUV_steinerTupleWeight_continuous κ).measurable.comp
      (by fun_prop)).ennreal_ofReal
  · split <;> fun_prop

private theorem continuumSourceRemainderWeight_half_le {κ s : ℝ} (hκ : 0 ≤ κ)
    {k : ℕ} (x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) :
    continuumSourceRemainderWeight κ (s / 2) x ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ max 1 k) * continuumSourceRemainderWeight κ s x := by
  let W (t : ℝ) := ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => t • x i))
  have hW : W (s / 2) ≤ W s := by
    have H := referencePlanar_p115_steinerWeight_smul_le (1 / 2) κ
      (by norm_num) (by norm_num) hκ (fun i => s • x i)
    simpa only [referencePlanar_steinerWeight, smul_smul, one_div, inv_mul_eq_div] using H
  by_cases hk : k = 0
  · subst k
    let d := ‖x (.inl 0) - x (.inr 0)‖ + ‖x (.inl 1) - x (.inr 0)‖
    change ENNReal.ofReal ((s / 2) ^ (0 : ℕ)) * W (s / 2) *
      (if (0 : ℕ) = 0 then ENNReal.ofReal (s / 2 * d) else 1) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ max 1 0) *
          (ENNReal.ofReal (s ^ (0 : ℕ)) * W s * (if (0 : ℕ) = 0 then ENNReal.ofReal (s * d) else 1))
    simp only [Nat.max_zero, pow_one, pow_zero, ENNReal.ofReal_one, one_mul, ite_true]
    rw [show s / 2 * d = (1 / 2) * (s * d) by ring, ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
    calc
      _ ≤ W s * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (s * d)) := by gcongr
      _ = _ := by ac_rfl
  · have hk₁ : 1 ≤ k := by omega
    simp only [continuumSourceRemainderWeight, hk, ite_false, mul_one, max_eq_right hk₁]
    rw [show (s / 2) ^ k = (1 / 2) ^ k * s ^ k by rw [show s / 2 = (1 / 2) * s by ring, mul_pow],
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k), mul_assoc]
    gcongr

private theorem normalized_sourceCarry_factor_le {A : ℝ}
    (hA₀ : 0 ≤ A) (hA : A ≤ (2 : ℝ) ^ (1 / 16 : ℝ)) (k : ℕ) :
    A ^ (k + 1) * (1 / 2 : ℝ) ^ max 1 k ≤ (2 : ℝ) ^ (-(7 / 8 : ℝ)) := by
  let r := (2 : ℝ) ^ (1 / 16 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by norm_num) (by norm_num)
  have hr₂ : r ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 / 16 : ℝ) ≤ 1 by norm_num))
  obtain ⟨m, hm⟩ : ∃ m, max 1 k = m + 1 := ⟨max 1 k - 1, by omega⟩
  have hpow : A ^ (k + 1) ≤ r ^ (max 1 k + 1) :=
    (pow_le_pow_left₀ hA₀ hA _).trans (pow_le_pow_right₀ hr (by omega))
  have hrate : r ^ 2 / 2 = (2 : ℝ) ^ (-(7 / 8 : ℝ)) := by
    dsimp only [r]
    calc
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) / (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ = _ := by rw [← Real.rpow_sub (by norm_num : 0 < (2 : ℝ))]; norm_num
  calc
    _ ≤ r ^ (max 1 k + 1) * (1 / 2 : ℝ) ^ max 1 k :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (r ^ 2 / 2) * (r / 2) ^ m := by
      rw [hm, show m + 1 + 1 = m + 2 by omega, pow_add, pow_succ (1 / 2 : ℝ)]
      simp only [div_pow, one_pow]
      ring
    _ ≤ _ := by
      rw [← hrate]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) (show r / 2 ≤ 1 by linarith))

/-- Carrying a signed remainder with zero contractions through one dyadic
step, and dividing once per fermion pair, spends at most `2^(-7/8)`.
At degree two the decay comes from the centered first moment. At all higher
even degrees the engineering factor supplies it (Proposition 5.31 [`prop:source-flow-bound`]; the proof of Lemma 5.32 [`lem:marked-source-comparison`]).
Here `a` is the inverse field ratio. -/
theorem continuumSourceRemainder_carry_variation_le {κ s : ℝ} (hκ : 0 ≤ κ)
    (a : ℂ) (ha : ‖a‖ ≤ (2 : ℝ) ^ (1 / 16 : ℝ)) {k : ℕ}
    (μ : VectorMeasure ((Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    (∫⁻ x, continuumSourceRemainderWeight κ (s / 2) x
        ∂((a ^ (k + 1)) • μ).variation) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(7 / 8 : ℝ))) *
        ∫⁻ x, continuumSourceRemainderWeight κ s x ∂μ.variation := by
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  change ‖a ^ (k + 1)‖ₑ * _ ≤ _
  rw [← ofReal_norm, norm_pow]
  have H := lintegral_mono (μ := μ.variation)
    (fun x => continuumSourceRemainderWeight_half_le (s := s) hκ x)
  rw [lintegral_const_mul _ (continuumSourceRemainderWeight_measurable κ s k)] at H
  refine (mul_le_mul_right H _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖a‖ ^ (k + 1))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (normalized_sourceCarry_factor_le (norm_nonneg _) ha k)) _

end TiltedIsing.Impl.Reference.Packet7R1
