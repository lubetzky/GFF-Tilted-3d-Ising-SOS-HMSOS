-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledCountedSubsets
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.Tactic

/-! # Degree reserve for contracted labelled unary subsets -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The proper even retained subsets each spend at least two contracted
occurrences. Reserve those occurrences before summing the binomial series,
so the contraction bound is uniform in the original field degree. -/
theorem labelledUnary_contractedSubsetReserve
    (f : ℕ) (hf : Even f) (a ρ Γ : ℝ) (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hΓ : 0 ≤ Γ) (hReserve : a + ρ/4 ≤ ρ) (hGram : Γ ≤ (ρ/4)^2) :
    let S := {K : Finset (Fin f) // K.card < f ∧ Even K.card}
    (∑ K : S, ENNReal.ofReal (a^K.val.card) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees
        (fun _ : Fin 1 => f - K.val.card)) : ℝ≥0∞) *
        ENNReal.ofReal (Γ^((f-K.val.card)/2)))) ≤
      ENNReal.ofReal ((16 * Γ / ρ^2) * ρ^f) := by
  classical
  intro S
  let b := ρ / 4
  have hb : 0 < b := by dsimp [b]; positivity
  let C := Γ / b^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpow (K : S) : Γ^((f-K.val.card)/2) ≤ C * b^(f-K.val.card) := by
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := K.property.2
    have hlt := K.property.1
    let q := (f-K.val.card)/2
    have hq : 1 ≤ q := by dsimp [q]; omega
    have hdiff : f-K.val.card = 2*q := by dsimp [q]; omega
    rw [show (f-K.val.card)/2 = q from rfl, hdiff, pow_mul]
    calc
      _ = Γ * Γ^(q-1) := by rw [← pow_succ', Nat.sub_add_cancel hq]
      _ ≤ Γ * (b^2)^(q-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΓ hGram _) hΓ
      _ = C * (b^2)^q := by
        have he : (b^2)^q = (b^2)^(q-1) * b^2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
        rw [he]
        dsimp [C]
        field_simp
  calc
    _ ≤ ∑ K : S, ENNReal.ofReal C * ENNReal.ofReal (a^K.val.card * b^(f-K.val.card)) := by
      apply Finset.sum_le_sum
      intro K _
      have hc := jetKernelOneStep_single_assignment_count
        (fun _ : Fin 1 => f-K.val.card)
      have hc' : (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun _ : Fin 1 => f - K.val.card)) : ℝ≥0∞) ≤ 1 := by exact_mod_cast hc
      refine (mul_le_mul' le_rfl (mul_le_mul' hc' (ENNReal.ofReal_le_ofReal (hpow K)))).trans_eq ?_
      rw [one_mul, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ ≤ ENNReal.ofReal C * ∑ K : Finset (Fin f),
        ENNReal.ofReal (a^K.card * b^(f-K.card)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul' le_rfl
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun K : Finset (Fin f) => K.card < f ∧ Even K.card)
        (fun K => ENNReal.ofReal (a^K.card * b^(f-K.card)))]
      exact le_self_add
    _ = ENNReal.ofReal (C * (a+b)^f) := by
      rw [ENNReal.ofReal_mul hC]
      congr 1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun K _ => by positivity), ← Finset.powerset_univ,
        Finset.sum_powerset_apply_card (fun k => a^k * b^(f-k)), add_pow]
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hcoef : C = 16 * Γ / ρ^2 := by
        dsimp [C,b]
        field_simp
        ring
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hReserve _) (by positivity)

/-- Choose one degree weight after fixing the Gram and trim constants.
With this choice, applying the trim bound to the contracted unary estimate
costs at most one quarter of the incoming mass. -/
theorem exists_labelledUnary_trim_degreeWeight (Γ cT : ℝ) (hΓ : 0 ≤ Γ) (hcT : 0 ≤ cT) :
    ∃ ρ : ℝ, 0 < ρ ∧ 256 * Real.sqrt Γ ≤ ρ ∧ cT * (64 * Γ / ρ^2) ≤ 1/4 := by
  let ρ := 1 + 256 * Real.sqrt Γ + 16 * Real.sqrt (cT*Γ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hSqrt : 16 * Real.sqrt (cT*Γ) ≤ ρ := by
    dsimp [ρ]
    linarith [Real.sqrt_nonneg Γ]
  refine ⟨ρ, hρ, by dsimp [ρ]; linarith [Real.sqrt_nonneg (cT*Γ)], ?_⟩
  have hsq : 256 * (cT*Γ) ≤ ρ^2 := by
    calc
      _ = (16 * Real.sqrt (cT*Γ))^2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hcT hΓ)]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hSqrt _
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hρ _)).mpr
  linarith

end TiltedIsing.Impl.Reference.Packet7R1
