-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceJetConvolution
import Mathlib.Tactic

/-!
# Closing the two-coordinate reciprocal recurrence

These estimates are infrastructure for the Gevrey inversion on the common
annulus in the proof of Lemma 5.18 [`lem:infrared-covariance`]. The recurrence is an explicit helper hypothesis,
not a premise of the source infrared-covariance statement.
-/

public section
namespace TiltedIsing.Impl.RG
open scoped BigOperators

/-- A finite geometric sum is bounded by its positive geometric majorant. -/
theorem infraredJet_geometricSum_le (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) ≤ (1 - r)⁻¹ := by
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  induction n with
  | zero => simpa using (inv_nonneg.mpr hd.le)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ, ← Finset.sum_mul]
    simp only [pow_zero]
    have heq : (1 - r)⁻¹ * r + 1 = (1 - r)⁻¹ := by
      field_simp
      ring
    calc
      _ ≤ (1 - r)⁻¹ * r + 1 := by gcongr
      _ = _ := heq

/-- The nonzero part of a rectangular geometric sum costs only four times
its ratio, uniformly in both side lengths. -/
theorem infraredJet_geometricTail_le (a b : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hr4 : r ≤ 1 / 4) :
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i + j = 0 then (0 : ℝ) else r ^ (i + j)) ≤ 4 * r := by
  have hr1 : r < 1 := by linarith
  have hd : 0 < 1 - r := by linarith
  have hsplit : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i + j = 0 then (0 : ℝ) else r ^ (i + j)) =
      (∑ i ∈ Finset.range (a + 1), r ^ i) *
        (∑ j ∈ Finset.range (b + 1), r ^ j) - 1 := by
    have hterm (i j : ℕ) : (if i + j = 0 then (0 : ℝ) else r ^ (i + j)) =
        r ^ i * r ^ j - (if i = 0 then if j = 0 then 1 else 0 else 0) := by
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [hi, hj, pow_add, Nat.add_eq_zero_iff]
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ,
      if_true, sub_self, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsplit]
  have ha := infraredJet_geometricSum_le r hr hr1 (a + 1)
  have hb := infraredJet_geometricSum_le r hr hr1 (b + 1)
  have hmul : (∑ i ∈ Finset.range (a + 1), r ^ i) *
      (∑ j ∈ Finset.range (b + 1), r ^ j) ≤ (1 - r)⁻¹ ^ 2 := by
    simpa only [pow_two] using mul_le_mul ha hb
      (Finset.sum_nonneg (fun _ _ => pow_nonneg hr _)) (by positivity)
  have hrat : (1 - r)⁻¹ ^ 2 - 1 ≤ 4 * r := by
    have hinv : (1 - r)⁻¹ ^ 2 = 1 / (1 - r) ^ 2 := by simp [one_div, inv_pow]
    rw [hinv]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    nlinarith [mul_nonneg hr (show 0 ≤ 2 - 7 * r by linarith),
      mul_nonneg hr (sq_nonneg r)]
  linarith

/-- The two-coordinate reciprocal Leibniz recurrence preserves the
factorial-square majorant. The radius absorbs only the numerator constants
and the reciprocal lower bound, with no dependence on the derivative order. -/
theorem infraredJet_reciprocal_bound_of_recursion
    (u : ℕ → ℕ → ℝ) (A B C K R : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : 0 < R) (hRB : 4 * B ≤ R) (hRK : 4 * K * A * B ≤ R)
    (hzero : u 0 0 ≤ C)
    (hrec : ∀ a b, 0 < a + b → u a b ≤ K * A *
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        if i + j = 0 then 0 else
          (a.choose i : ℝ) * (b.choose j : ℝ) * B ^ (i + j) *
            (Nat.factorial (i + j) : ℝ) ^ 2 * u (a - i) (b - j)) :
    ∀ a b, u a b ≤ C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let r := B / R
  have hr : 0 ≤ r := div_nonneg hB hR.le
  have hr4 : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ hR).mpr
    linarith
  have hsmall : K * A * (4 * r) ≤ 1 := by
    dsimp [r]
    have hh : (4 * K * A * B) / R ≤ 1 := (div_le_one₀ hR).mpr hRK
    convert hh using 1 <;> ring
  have hmain : ∀ n a b, a + b = n →
      u a b ≤ C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hab
      by_cases hn : n = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a b n
        simpa using hzero
      have hnpos : 0 < a + b := by omega
      let T := C * R ^ n * (Nat.factorial n : ℝ) ^ 2
      have hT : 0 ≤ T := by dsimp [T]; positivity
      have hterm : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
          (if i + j = 0 then 0 else
            (a.choose i : ℝ) * (b.choose j : ℝ) * B ^ (i + j) *
              (Nat.factorial (i + j) : ℝ) ^ 2 * u (a - i) (b - j)) ≤
          T * (if i + j = 0 then 0 else r ^ (i + j)) := by
        intro i hi j hj
        by_cases hij : i + j = 0
        · simp [hij]
        simp only [hij, ↓reduceIte]
        have hia : i ≤ a := by simpa using Finset.mem_range_succ_iff.mp hi
        have hjb : j ≤ b := by simpa using Finset.mem_range_succ_iff.mp hj
        have hk : i + j ≤ n := by omega
        have hrem : (a - i) + (b - j) = n - (i + j) := by omega
        have hlt : n - (i + j) < n := by omega
        have hu := ih (n - (i + j)) hlt (a - i) (b - j) hrem
        have hf := infraredJet_factorialTerm_le a b i j hia hjb
        rw [hab] at hf
        have hp : B ^ (i + j) * R ^ (n - (i + j)) =
            R ^ n * r ^ (i + j) := by
          dsimp [r]
          rw [div_pow, ← mul_div_assoc]
          apply (eq_div_iff (pow_ne_zero _ hR.ne')).mpr
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
          ring
        calc
          _ ≤ (a.choose i : ℝ) * (b.choose j : ℝ) * B ^ (i + j) *
              (Nat.factorial (i + j) : ℝ) ^ 2 *
              (C * R ^ (n - (i + j)) *
                (Nat.factorial (n - (i + j)) : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hu (by positivity)
          _ = C * (B ^ (i + j) * R ^ (n - (i + j))) *
              ((a.choose i : ℝ) * (b.choose j : ℝ) *
                (Nat.factorial (i + j) : ℝ) ^ 2 *
                (Nat.factorial (n - (i + j)) : ℝ) ^ 2) := by ring
          _ ≤ C * (R ^ n * r ^ (i + j)) * (Nat.factorial n : ℝ) ^ 2 := by
            rw [hp]
            exact mul_le_mul_of_nonneg_left hf (by positivity)
          _ = T * r ^ (i + j) := by dsimp [T]; ring
      calc
        u a b ≤ K * A *
            ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              if i + j = 0 then 0 else
                (a.choose i : ℝ) * (b.choose j : ℝ) * B ^ (i + j) *
                  (Nat.factorial (i + j) : ℝ) ^ 2 * u (a - i) (b - j) :=
          hrec a b hnpos
        _ ≤ K * A *
            ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              T * (if i + j = 0 then 0 else r ^ (i + j)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hA)
          exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hterm i hi))
        _ = T * (K * A *
            ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              if i + j = 0 then 0 else r ^ (i + j)) := by
          simp_rw [← Finset.mul_sum]
          ring
        _ ≤ T * (K * A * (4 * r)) := by
          gcongr
          exact infraredJet_geometricTail_le a b r hr hr4
        _ ≤ T := by simpa using mul_le_mul_of_nonneg_left hsmall hT
  intro a b
  exact hmain (a + b) a b rfl

end TiltedIsing.Impl.RG
