-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Int.Interval

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.V2

/-- The triangular Fourier multiplier of the Fejér kernel of order `q`. -/
@[expose] def fejerBoxWeight (q : ℕ) (k : ℤ) : ℝ :=
  ((q : ℝ) - |(k : ℝ)|) / q

/-- The one-dimensional Fejér kernel with period `ℓ` and unit mass. -/
@[expose] def fejerBoxKernel (ℓ : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  ℓ⁻¹ * ∑ k ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
    fejerBoxWeight q k * Real.cos ((k : ℝ) * (2 * Real.pi / ℓ) * x)

private theorem card_fejer_pairs (q k : ℤ) (hk : k ∈ Finset.Icc (-q) q) :
    ((Finset.filter (fun p : ℤ × ℤ ↦ p.1 - p.2 = k)
      (Finset.Ico 0 q ×ˢ Finset.Ico 0 q)).card : ℤ) = q - |k| := by
  have hk' := Finset.mem_Icc.mp hk
  have hcard : (Finset.filter (fun p : ℤ × ℤ ↦ p.1 - p.2 = k)
      (Finset.Ico 0 q ×ˢ Finset.Ico 0 q)).card =
      (Finset.Ico (max 0 (-k)) (min q (q - k))).card := by
    apply Finset.card_bij' (fun p _ ↦ p.2) (fun j _ ↦ (j + k, j))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, max_le_iff,
        lt_min_iff] at hp ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, max_le_iff,
        lt_min_iff] at hj ⊢
      omega
    · intro p hp
      exact Prod.ext (by simp at hp; omega) rfl
    · intros; rfl
  rw [hcard, Int.card_Ico_of_le]
  · rcases le_total 0 k with h | h
    · rw [abs_of_nonneg h, max_eq_left (by omega), min_eq_right (by omega), sub_zero]
    · rw [abs_of_nonpos h, max_eq_right (by omega), min_eq_left (by omega)]
  · omega

private theorem sum_fejer_pairs (q : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Finset.Ico 0 (q : ℤ), ∑ j ∈ Finset.Ico 0 (q : ℤ), f (i - j)) =
      ∑ k ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), ((q : ℝ) - |(k : ℝ)|) * f k := by
  rw [← Finset.sum_product']
  have hmap : (↑(Finset.Ico 0 (q : ℤ) ×ˢ Finset.Ico 0 (q : ℤ)) : Set (ℤ × ℤ)).MapsTo
      (fun p ↦ p.1 - p.2) (↑(Finset.Icc (-(q : ℤ)) (q : ℤ)) : Set ℤ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro k hk
  trans ∑ p ∈ (Finset.Ico 0 (q : ℤ) ×ˢ Finset.Ico 0 (q : ℤ)).filter
      (fun p : ℤ × ℤ ↦ p.1 - p.2 = k), f k
  · apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc := congrArg (fun n : ℤ ↦ (n : ℝ)) (card_fejer_pairs q k hk)
    push_cast at hc
    rw [hc]

private theorem fejerBoxKernel_eq_squares (ℓ : ℝ) (q : ℕ) (x : ℝ) :
    fejerBoxKernel ℓ q x =
      (ℓ⁻¹ / q) *
        ((∑ i ∈ Finset.Ico 0 (q : ℤ), Real.cos ((i : ℝ) * (2 * Real.pi / ℓ) * x)) ^ 2 +
         (∑ i ∈ Finset.Ico 0 (q : ℤ), Real.sin ((i : ℝ) * (2 * Real.pi / ℓ) * x)) ^ 2) := by
  unfold fejerBoxKernel fejerBoxWeight
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  simp only [mul_div_assoc, ← sum_fejer_pairs]
  congr 1
  simp_rw [Int.cast_sub, sub_mul, Real.cos_sub, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- The normalized Fejér kernel is pointwise nonnegative. -/
theorem fejerBoxKernel_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℕ) (x : ℝ) :
    0 ≤ fejerBoxKernel ℓ q x := by
  rw [fejerBoxKernel_eq_squares]
  positivity

/-- The Fejér kernel on a period of length `ℓ` has height at most `q / ℓ`. -/
theorem fejerBoxKernel_le {ℓ : ℝ} (hℓ : 0 < ℓ) {q : ℕ} (hq : 0 < q) (x : ℝ) :
    fejerBoxKernel ℓ q x ≤ q / ℓ := by
  have heq : fejerBoxKernel ℓ q x =
      (ℓ⁻¹ / q) * ∑ i ∈ Finset.Ico 0 (q : ℤ), ∑ j ∈ Finset.Ico 0 (q : ℤ),
        Real.cos (((i - j : ℤ) : ℝ) * (2 * Real.pi / ℓ) * x) := by
    unfold fejerBoxKernel fejerBoxWeight
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    simp only [mul_div_assoc, ← sum_fejer_pairs]
  rw [heq]
  calc
    _ ≤ (ℓ⁻¹ / q) * ∑ i ∈ Finset.Ico 0 (q : ℤ), ∑ j ∈ Finset.Ico 0 (q : ℤ),
        (1 : ℝ) := by
      gcongr with i hi j hj
      exact Real.cos_le_one _
    _ = _ := by
      simp only [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul,
        mul_one]
      have hq' : (q : ℝ) ≠ 0 := by positivity
      field_simp

/-- On the target box both one-dimensional multipliers are at least one half. -/
theorem fejerBoxWeight_mul_ge_quarter (N : ℕ) {k l : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ))
    (hl : l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    (1 / 4 : ℝ) ≤ fejerBoxWeight (2 * N + 2) k * fejerBoxWeight (2 * N + 2) l := by
  have hhalf (j : ℤ) (hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
      (1 / 2 : ℝ) ≤ fejerBoxWeight (2 * N + 2) j := by
    have hj' := Finset.mem_Icc.mp hj
    have hj'' : |(j : ℝ)| ≤ N := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hj'.1, by exact_mod_cast hj'.2⟩
    unfold fejerBoxWeight
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  have h := mul_le_mul (hhalf k hk) (hhalf l hl) (by norm_num)
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hhalf k hk))
  norm_num at h ⊢
  exact h

private theorem intervalIntegral_fejer_cos {ℓ : ℝ} (hℓ : 0 < ℓ)
    {k : ℤ} (hk : k ≠ 0) (a : ℝ) :
    (∫ x in a..a + ℓ, Real.cos ((k : ℝ) * (2 * Real.pi / ℓ) * x)) = 0 := by
  have hc : (k : ℝ) * (2 * Real.pi / ℓ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk) (by positivity)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
  have h : ((k : ℝ) * (2 * Real.pi / ℓ)) * (a + ℓ) =
      (k : ℝ) * (2 * Real.pi / ℓ) * a + (k : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [h, Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

/-- The unit-mass normalization holds on every interval of one period. -/
theorem intervalIntegral_fejerBoxKernel {ℓ : ℝ} (hℓ : 0 < ℓ) {q : ℕ} (hq : 0 < q)
    (a : ℝ) : (∫ x in a..a + ℓ, fejerBoxKernel ℓ q x) = 1 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  simp only [fejerBoxKernel, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [fejerBoxWeight, hq', hℓ.ne']
    · intro k _ hk
      rw [intervalIntegral.integral_const_mul, intervalIntegral_fejer_cos hℓ hk, mul_zero]
    · simp
  · intro k _
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem fejerBoxWeight_nonneg {q : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(q : ℤ)) (q : ℤ)) : 0 ≤ fejerBoxWeight q k := by
  have hk' := Finset.mem_Icc.mp hk
  have h : |(k : ℝ)| ≤ q := abs_le.mpr
    ⟨by exact_mod_cast hk'.1, by exact_mod_cast hk'.2⟩
  exact div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg q)

theorem continuous_fejerBoxKernel (ℓ : ℝ) (q : ℕ) :
    Continuous (fejerBoxKernel ℓ q) := by
  unfold fejerBoxKernel
  fun_prop

private theorem sum_fejerBoxWeight_sin (ℓ : ℝ) (q : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      fejerBoxWeight q k * Real.sin ((k : ℝ) * (2 * Real.pi / ℓ) * x)) = 0 := by
  let f (k : ℤ) := fejerBoxWeight q k * Real.sin ((k : ℝ) * (2 * Real.pi / ℓ) * x)
  let s := Finset.Icc (-(q : ℤ)) (q : ℤ)
  change (∑ k ∈ s, f k) = 0
  have hneg (k : ℤ) : f (-k) = -f k := by
    simp [f, fejerBoxWeight, neg_mul, mul_neg, Real.sin_neg]
  have h : (∑ k ∈ s, f k) = ∑ k ∈ s, f (-k) := by
    refine Finset.sum_bij' (fun k _ ↦ -k) (fun k _ ↦ -k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s, Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [s, Finset.mem_Icc] at hk ⊢
      omega
    · intro k _
      exact neg_neg k
    · intro k _
      exact neg_neg k
    · intro k _
      rw [neg_neg]
  simp only [hneg, Finset.sum_neg_distrib] at h
  linarith

/-- Fourier expansion of the product of the two normalized kernels. -/
theorem fejerBoxKernel_mul (ℓ : ℝ) (q : ℕ) (x y : ℝ) :
    fejerBoxKernel ℓ q x * fejerBoxKernel ℓ q y =
      ℓ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        ∑ l ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          (fejerBoxWeight q k * fejerBoxWeight q l) *
            Real.cos ((k : ℝ) * (2 * Real.pi / ℓ) * x + (l : ℝ) * (2 * Real.pi / ℓ) * y) := by
  unfold fejerBoxKernel
  simp_rw [Real.cos_add, mul_sub, Finset.sum_sub_distrib,
    show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_fejerBoxWeight_sin]
  ring

end TiltedIsing.V2
