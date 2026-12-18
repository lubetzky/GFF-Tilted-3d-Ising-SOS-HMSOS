-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Geometric estimates for the native one-source half-rate -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- One dyadic step with decay exponent `s`. -/
@[expose] noncomputable def decay (s : ℝ) : ℝ := (2 : ℝ) ^ (-s)

theorem decay_pos (s : ℝ) : 0 < decay s := Real.rpow_pos_of_pos (by norm_num) _

theorem decay_lt_one {s : ℝ} (hs : 0 < s) : decay s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)

theorem decay_div (s t : ℝ) : decay s / decay t = decay (s - t) := by
  unfold decay
  rw [← Real.rpow_sub (by norm_num)]
  congr 1
  ring

theorem decay_pow (s : ℝ) (j : ℕ) : decay s ^ j = (2 : ℝ) ^ (-s * (j : ℝ)) := by
  unfold decay
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The mass of a finite geometric sum is bounded by the whole geometric series. -/
theorem sum_range_pow_le {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    ∑ k ∈ range n, r ^ k ≤ 1 / (1 - r) := by
  have hs := hasSum_geometric_of_lt_one hr hr₁
  rw [one_div, ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hr _)

/-- Extract the slower exponential from a causal convolution. -/
theorem pow_mul_pow_eq {r s : ℝ} (hr : 0 < r) {j h : ℕ} (hh : h ≤ j) :
    s ^ (j - h) * r ^ h = r ^ j * (s / r) ^ (j - h) := by
  have hj : r ^ j = r ^ (j - h) * r ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hh]
  rw [hj, div_pow]
  have hpow : r ^ (j - h) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp

/-- Uniform convolution bound, including the receiving shell. -/
theorem geometric_convolution_le {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s < r) (j : ℕ) :
    ∑ h ∈ range (j + 1), s ^ (j - h) * r ^ h ≤ r ^ j / (1 - s / r) := by
  have heq : (∑ h ∈ range (j + 1), s ^ (j - h) * r ^ h) =
      r ^ j * ∑ h ∈ range (j + 1), (s / r) ^ (j - h) := by
    rw [mul_sum]
    exact sum_congr rfl (fun h hh => pow_mul_pow_eq hr
      (Nat.lt_succ_iff.mp (mem_range.mp hh)))
  rw [heq]
  have hreflect :
      (∑ h ∈ range (j + 1), (s / r) ^ (j - h)) = ∑ h ∈ range (j + 1), (s / r) ^ h := by
    simpa using (sum_range_reflect (fun h => (s / r) ^ h) (j + 1))
  rw [hreflect]
  calc
    _ ≤ r ^ j * (1 / (1 - s / r)) := mul_le_mul_of_nonneg_left
      (sum_range_pow_le (div_nonneg hs hr.le) ((div_lt_one hr).mpr hsr) (j + 1))
      (pow_nonneg hr.le _)
    _ = _ := by ring

/-- The half-weighted causal contraction, with the sum strictly below the
receiving shell. -/
theorem increments_le_of_recursion {I : ℕ → ℝ} {A B r s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s < r)
    (hsmall : B / (1 - s / r) ≤ 1 / 2)
    (hrec : ∀ j, I j ≤ A * r ^ j + B * ∑ h ∈ range j, s ^ (j - h) * I h) :
    ∀ j, I j ≤ 2 * A * r ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hsum : (∑ h ∈ range j, s ^ (j - h) * I h) ≤
        (2 * A) * (r ^ j / (1 - s / r)) := by
      calc
        _ ≤ ∑ h ∈ range j, (2 * A) * (s ^ (j - h) * r ^ h) := by
          apply sum_le_sum
          intro h hh
          rw [← mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ih h (mem_range.mp hh)) (pow_nonneg hs _)
        _ = (2 * A) * (∑ h ∈ range j, s ^ (j - h) * r ^ h) := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ j))
            (fun h _ _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr.le _))).trans
            (geometric_convolution_le hr hs hsr j)) (by positivity)
    calc
      _ ≤ A * r ^ j + B * ((2 * A) * (r ^ j / (1 - s / r))) :=
        (hrec j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB))
      _ = A * r ^ j + (B / (1 - s / r)) * (2 * A * r ^ j) := by ring
      _ ≤ A * r ^ j + (1 / 2) * (2 * A * r ^ j) := by gcongr
      _ = _ := by ring

/-- Sum successive distances with a geometric bound starting at a fixed shell. -/
theorem dist_le_of_increments {α : Type*} [PseudoMetricSpace α] (f : ℕ → α)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r < 1) {i j : ℕ} (hij : i ≤ j)
    (h : ∀ n, i ≤ n → n < j → dist (f n) (f (n + 1)) ≤ A * r ^ n) :
    dist (f i) (f j) ≤ A * r ^ i / (1 - r) := by
  let g := fun n => f (i + n)
  have hstep (n : ℕ) (hn : n < j - i) :
      dist (g n) (g (n + 1)) ≤ (A * r ^ i) * r ^ n := by
    rw [mul_assoc, ← pow_add]
    simpa only [g, Nat.add_assoc] using h (i + n) (by omega) (by omega)
  have hd : dist (g 0) (g (j - i)) ≤ ∑ n ∈ range (j - i), (A * r ^ i) * r ^ n :=
    dist_le_range_sum_of_dist_le (f := g) (j - i) (fun {_} hn => hstep _ hn)
  calc
    dist (f i) (f j) = dist (g 0) (g (j - i)) := by simp [g, Nat.add_sub_cancel' hij]
    _ ≤ _ := hd
    _ = (A * r ^ i) * ∑ n ∈ range (j - i), r ^ n := (mul_sum ..).symm
    _ ≤ (A * r ^ i) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left
      (sum_range_pow_le hr hr₁ _) (mul_nonneg hA (pow_nonneg hr _))
    _ = _ := by ring

/-- A complete metric space contains the limit of geometrically small increments,
with the same decay rate in the tail. -/
theorem exists_limit_of_increments {α : Type*} [MetricSpace α] [CompleteSpace α]
    (f : ℕ → α) {A r : ℝ} (hr : r < 1)
    (h : ∀ n, dist (f n) (f (n + 1)) ≤ A * r ^ n) :
    ∃ b, Tendsto f atTop (𝓝 b) ∧ ∀ j, dist (f j) b ≤ A * r ^ j / (1 - r) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r A hr h)
  exact ⟨b, hb, fun j => dist_le_of_le_geometric_of_tendsto r A hr h hb j⟩

end TiltedIsing.Impl.Reference.Packet7R1
