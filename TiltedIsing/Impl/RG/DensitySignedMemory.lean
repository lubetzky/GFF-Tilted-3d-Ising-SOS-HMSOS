-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferFromRatio
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Signed one-source recursion estimates -/

public section

namespace TiltedIsing.Impl.RG

open Finset TiltedIsing.Impl.Reference.Packet7R1

/-- The two path reserves and the coarse source-growth estimate give the
one-source defect rate at the receiving shell. -/
theorem packet8_densityDefect_le_of_path_and_growth
    {e Γ : ℕ → ℂ} {E M d : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hGrowth : ∀ t, ‖Γ t‖ ≤ M * ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ t)
    (hPath : ∀ j, ‖e j‖ ≤ E * d * decay (1 / 4) ^ j +
      E * d * decay (1 / 8) ^ j * ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * ‖Γ t‖) :
    ∀ j, ‖e j‖ ≤ (E + E * M / (1 - decay (1 / 4))) * d * decay (1 / 16) ^ j := by
  intro j
  let R : ℝ := 2 ^ (1 / 16 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by norm_num)
  have hs := (decay_pos (1 / 4)).le
  have hs₁ := decay_lt_one (show (0 : ℝ) < 1 / 4 by norm_num)
  have hFast : decay (1 / 4) ≤ decay (1 / 16) := by
    unfold decay
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hSum : (∑ t ∈ range (j + 1), decay (1 / 4) ^ (j-t) * ‖Γ t‖) ≤
      M * R ^ j * (1 / (1 - decay (1 / 4))) := by
    calc
      _ ≤ ∑ t ∈ range (j + 1), (M * R ^ j) * decay (1 / 4) ^ (j-t) := by
        apply sum_le_sum
        intro t ht
        rw [mul_comm (M * R ^ j)]
        exact mul_le_mul_of_nonneg_left
          ((hGrowth t).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (mem_range.mp ht))) hM))
          (pow_nonneg hs _)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← show (∑ t ∈ range (j + 1), decay (1 / 4) ^ t) =
            ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j-t) from
          (sum_range_reflect (fun t => decay (1 / 4) ^ t) (j + 1)).symm]
        exact sum_range_pow_le hs hs₁ _
  have hRate : decay (1 / 8) * R = decay (1 / 16) := by
    unfold decay R
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    norm_num
  calc
    _ ≤ E * d * decay (1 / 16) ^ j +
        E * d * decay (1 / 8) ^ j * (M * R ^ j * (1 / (1 - decay (1 / 4)))) :=
      (hPath j).trans (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hFast _) (by positivity))
        (mul_le_mul_of_nonneg_left hSum (mul_nonneg (mul_nonneg hE hd) (pow_nonneg (decay_pos _).le _))))
    _ = _ := by rw [← hRate, mul_pow]; ring

private theorem densityMemory_telescope_le {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (I : ℕ → ℝ) (hI : ∀ l, 0 ≤ I l) (j : ℕ) :
    (∑ t ∈ range (j + 1), s ^ (j-t) * ∑ l ∈ Ico t j, I l) ≤
      (1 / (1 - s)) * ∑ l ∈ range j, s ^ (j-l) * I l := by
  have hFilter (t : ℕ) : Ico t j = (range j).filter (fun l => t ≤ l) := by
    ext l
    simp [and_comm]
  calc
    _ = ∑ l ∈ range j, (∑ t ∈ range (l+1), s ^ (j-t)) * I l := by
      simp only [hFilter, sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      rw [sum_mul]
      simp only [← sum_filter]
      congr 1
      ext t
      have hj := mem_range.mp hl
      simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      omega
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro l hl
      have hj := (mem_range.mp hl).le
      have hsum : (∑ t ∈ range (l+1), s ^ (j-t)) ≤ (1 / (1-s)) * s ^ (j-l) := by
        calc
          _ = s ^ (j-l) * ∑ t ∈ range (l+1), s ^ (l-t) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro t ht
            rw [← pow_add, show j-t = j-l+(l-t) by have := mem_range.mp ht; omega]
          _ ≤ _ := by
            rw [mul_comm (1 / (1-s))]
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs _)
            exact (sum_range_reflect (fun t => s ^ t) (l+1)).le.trans (sum_range_pow_le hs hs₁ _)
      calc
        _ ≤ ((1 / (1-s)) * s ^ (j-l)) * I l :=
          mul_le_mul_of_nonneg_right hsum (hI l)
        _ = _ := by ring

/-- The signed recursion on the two runs gives the half-weighted increment
bound for the ratio. The diagonal carry cancels before taking norms. -/
theorem packet8_densityRatio_bound_of_signedMemory
    {u q a e : ℕ → ℂ} {m : ℕ → ℕ → ℂ} {E B d : ℝ}
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hq : ∀ j, 1 / 2 ≤ ‖q j‖ ∧ ‖q j‖ ≤ 2)
    (hRef : ∀ j, q (j+1) = a j * q j + ∑ t ∈ range (j+1), m j t * q t)
    (hPhys : ∀ j, u (j+1) = a j * u j + (∑ t ∈ range (j+1), m j t * u t) + e j)
    (hMem : ∀ j t, t ≤ j → ‖m j t‖ ≤ B * d * decay (3 / 4) ^ (j-t))
    (hDefect : ∀ j, ‖e j‖ ≤ E * d * decay (1 / 16) ^ j) :
    let I j := ‖u (j+1) / q (j+1) - u j / q j‖
    ∀ j, I j ≤ (2 * E) * d * decay (1 / 32) ^ j +
      (4 * B / (1 - decay (3 / 4))) * d *
        ∑ l ∈ range j, decay (1 / 2) ^ (j-l) * I l := by
  let x t := u t / q t
  let I l := ‖x (l+1) - x l‖
  let s := decay (3 / 4)
  have hs := (decay_pos (3 / 4)).le
  have hs₁ := decay_lt_one (show (0 : ℝ) < 3 / 4 by norm_num)
  have hSlow : s ≤ decay (1 / 2) := by
    unfold s decay
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hFast : decay (1 / 16) ≤ decay (1 / 32) := by
    unfold decay
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hq₀ t : q t ≠ 0 := by
    intro h
    have hLower := (hq t).1
    rw [h, norm_zero] at hLower
    norm_num at hLower
  dsimp only
  intro j
  change I j ≤ _
  have hRec := packet8_densityRatio_succ_of_sharedMemory hq₀ (hRef j) (hPhys j)
  change x (j+1) - x j = (∑ t ∈ range (j+1), (m j t * q t / q (j+1)) *
    (x t - x j)) + e j / q (j+1) at hRec
  have hTel t (ht : t ≤ j) : ‖x t - x j‖ ≤ ∑ l ∈ Ico t j, I l := by
    rw [sum_Ico_eq_sum_range]
    have h := dist_le_range_sum_of_dist_le (f := fun n => x (t+n)) (j-t)
      (d := fun l => I (t+l)) (fun {l} _ => by
        rw [dist_comm, dist_eq_norm]
        simp only [I, Nat.add_assoc]
        exact le_rfl)
    simpa only [dist_eq_norm, Nat.add_sub_cancel' ht, add_zero] using h
  have hW t (ht : t ≤ j) : ‖m j t * q t / q (j+1)‖ ≤ (4 * B * d) * s ^ (j-t) := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith [(hq (j+1)).1])]
    calc
      _ ≤ (B * d * s ^ (j-t)) * 2 :=
        mul_le_mul (hMem j t ht) (hq t).2 (norm_nonneg _) (by positivity)
      _ = ((4 * B * d) * s ^ (j-t)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq (j+1)).1 (by positivity)
  have hErr : ‖e j / q (j+1)‖ ≤ (2 * E) * d * decay (1 / 32) ^ j := by
    rw [norm_div, div_le_iff₀ (by linarith [(hq (j+1)).1])]
    calc
      _ ≤ E * d * decay (1 / 32) ^ j := (hDefect j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (decay_pos _).le hFast _) (by positivity))
      _ = ((2 * E) * d * decay (1 / 32) ^ j) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq (j+1)).1
        (mul_nonneg (mul_nonneg (by positivity) hd) (pow_nonneg (decay_pos _).le _))
  have hSum : ‖∑ t ∈ range (j+1), (m j t * q t / q (j+1)) * (x t - x j)‖ ≤
      (4 * B * d) * ∑ t ∈ range (j+1), s ^ (j-t) * ∑ l ∈ Ico t j, I l := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    have ht' := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul (hW t ht') (hTel t ht') (norm_nonneg _) (by positivity)
  unfold I at ⊢
  rw [hRec]
  refine ((norm_add_le _ _).trans (add_le_add hSum hErr)).trans ?_
  have hTail := (densityMemory_telescope_le hs hs₁ I (fun _ => norm_nonneg _) j).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hSlow _) (norm_nonneg _))
        (one_div_nonneg.mpr (sub_nonneg.mpr hs₁.le)))
  have h := mul_le_mul_of_nonneg_left hTail (show 0 ≤ 4 * B * d by positivity)
  change _ ≤ (2 * E) * d * decay (1 / 32) ^ j +
      (4 * B / (1 - s)) * d * ∑ l ∈ range j, decay (1 / 2) ^ (j-l) * I l
  calc
    _ ≤ (4 * B * d) * ((1 / (1-s)) * ∑ l ∈ range j, decay (1 / 2) ^ (j-l) * I l) +
        (2 * E) * d * decay (1 / 32) ^ j := add_le_add h le_rfl
    _ = _ := by ring

end TiltedIsing.Impl.RG
