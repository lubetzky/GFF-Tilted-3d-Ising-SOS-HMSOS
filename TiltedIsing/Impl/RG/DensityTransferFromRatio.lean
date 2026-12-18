-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Geometric

/-! # Density transfer from the causal ratio estimate -/

public section

namespace TiltedIsing.Impl.RG

open Finset
open TiltedIsing.Impl.Reference.Packet7R1

/-- Subtracting the reference recursion cancels the shared diagonal carry.
The remaining memory terms see differences of the density ratio. -/
theorem packet8_densityRatio_succ_of_sharedMemory
    {u q : ℕ → ℂ} {a e : ℂ} {m : ℕ → ℂ} {j : ℕ}
    (hq : ∀ t, q t ≠ 0)
    (hRef : q (j + 1) = a * q j + ∑ t ∈ range (j + 1), m t * q t)
    (hPhys : u (j + 1) = a * u j + (∑ t ∈ range (j + 1), m t * u t) + e) :
    let x t := u t / q t
    x (j + 1) - x j =
      (∑ t ∈ range (j + 1), (m t * q t / q (j + 1)) * (x t - x j)) + e / q (j + 1) := by
  let x t := u t / q t
  have hx t : x t * q t = u t := div_mul_cancel₀ _ (hq t)
  change x (j + 1) - x j = _
  apply mul_right_cancel₀ (hq (j + 1))
  have hsum :
      (∑ t ∈ range (j + 1), (m t * q t / q (j + 1)) * (x t - x j)) * q (j + 1) =
        (∑ t ∈ range (j + 1), m t * u t) -
          x j * (∑ t ∈ range (j + 1), m t * q t) := by
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    calc
      _ = (m t * q t) * (x t - x j) := by
        rw [mul_right_comm, div_mul_cancel₀ _ (hq (j + 1))]
      _ = _ := by rw [← hx t]; ring
  rw [sub_mul, hx, hRef, hPhys, add_mul]
  rw [← hRef, hsum, div_mul_cancel₀ _ (hq (j + 1))]
  rw [hRef, mul_add]
  have hcarry : x j * (a * q j) = a * u j := by rw [← hx j]; ring
  rw [hcarry]
  ring

/-- The weighted ratio inequality gives both the limiting coefficient's
calibration and the physical density transfer at rate (2^{-j/32}). -/
theorem packet8_densityTransfer_of_ratioRecursion
    {u q : ℕ → ℂ} {bare : ℂ} {A B E M d : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hq : ∀ j, q j ≠ 0) (hqBound : ∀ j, ‖q j‖ ≤ M)
    (hzero : ‖u 0 / q 0 - bare‖ ≤ E * d)
    (hsmall : B * d / (1 - decay (1 / 2) / decay (1 / 32)) ≤ 1 / 2)
    (hRatio : let I j := ‖u (j + 1) / q (j + 1) - u j / q j‖
      ∀ j, I j ≤ A * d * decay (1 / 32) ^ j +
        B * d * ∑ l ∈ range j, decay (1 / 2) ^ (j - l) * I l) :
    ∃ c : ℂ, ‖c - bare‖ ≤ (2 * A / (1 - decay (1 / 32)) + E) * d ∧
      ∀ j, ‖u j - c * q j‖ ≤
        (2 * A * M / (1 - decay (1 / 32))) * d * (2 : ℝ) ^ (-(j : ℝ) / 32) := by
  let s := decay (1 / 32)
  let x j := u j / q j
  have hs : 0 < s := decay_pos _
  have hs₁ : s < 1 := decay_lt_one (by norm_num)
  have hslow : decay (1 / 2) < s := by
    unfold s decay
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hStep j : dist (x j) (x (j + 1)) ≤ (2 * (A * d)) * s ^ j := by
    rw [dist_comm, dist_eq_norm]
    exact increments_le_of_recursion (mul_nonneg hA hd) (mul_nonneg hB hd)
      hs (decay_pos _).le hslow hsmall hRatio j
  obtain ⟨c, _, hTail⟩ := exists_limit_of_increments x hs₁ hStep
  have hTail' j : ‖x j - c‖ ≤ (2 * A / (1 - s)) * d * s ^ j := by
    have h := hTail j
    rw [dist_eq_norm] at h
    exact h.trans_eq (by ring)
  refine ⟨c, ?_, fun j => ?_⟩
  · have h := hTail' 0
    rw [pow_zero, mul_one, norm_sub_rev] at h
    calc
      ‖c - bare‖ ≤ ‖c - x 0‖ + ‖x 0 - bare‖ :=
        by simpa only [dist_eq_norm] using dist_triangle c (x 0) bare
      _ ≤ _ := (add_le_add h hzero).trans_eq (by ring)
  · have hu : x j * q j = u j := div_mul_cancel₀ _ (hq j)
    calc
      ‖u j - c * q j‖ = ‖x j - c‖ * ‖q j‖ := by
        rw [← hu, ← sub_mul, norm_mul]
      _ ≤ ((2 * A / (1 - s)) * d * s ^ j) * M :=
        mul_le_mul (hTail' j) (hqBound j) (norm_nonneg _)
          ((norm_nonneg _).trans (hTail' j))
      _ = _ := by
        have hp : s ^ j = (2 : ℝ) ^ (-(j : ℝ) / 32) := by
          rw [decay_pow]
          congr 1
          ring
        rw [← hp]
        dsimp only [s]
        ring

end TiltedIsing.Impl.RG
