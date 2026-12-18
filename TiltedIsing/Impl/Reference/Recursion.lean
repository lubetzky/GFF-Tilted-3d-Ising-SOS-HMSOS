-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Increments
public import TiltedIsing.Impl.Reference.LagSum
import Mathlib.Tactic

/-! # The Volterra recursion in the multiplier-normalized sequence -/

public section

open Finset

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Subtract the characteristic drift from the normalized recursion. The lag
coefficient still multiplies the signed difference of the two densities. -/
theorem density_normalized_recursion {q : ℕ → ℂ} {a : ℕ → ℂ} {K : ℕ → ℕ → ℂ}
    {ρ : ℂ} (hρ : ρ ≠ 0)
    (hrec : ∀ j, q (j + 1) = a j * q j +
      ∑ l ∈ range (j + 1), K j l * q (j - l)) (j : ℕ) :
    let v := fun k => q k / ρ ^ k
    ρ * (v (j + 1) - v j) =
      (a j + (∑ l ∈ range (j + 1), K j l * (ρ⁻¹) ^ l) - ρ) * v j +
      ∑ l ∈ range (j + 1), K j l * (ρ⁻¹) ^ l * (v (j - l) - v j) := by
  let v (k : ℕ) := q k / ρ ^ k
  have hq (k : ℕ) : v k * ρ ^ k = q k := div_mul_cancel₀ _ (pow_ne_zero _ hρ)
  have hnorm : ρ * v (j + 1) = a j * v j +
      ∑ l ∈ range (j + 1), K j l * (ρ⁻¹) ^ l * v (j - l) := by
    apply mul_right_cancel₀ (pow_ne_zero j hρ)
    calc
      _ = v (j + 1) * ρ ^ (j + 1) := by rw [pow_succ]; ring
      _ = q (j + 1) := hq _
      _ = a j * q j + ∑ l ∈ range (j + 1), K j l * q (j - l) := hrec _
      _ = _ := by
        rw [add_mul, sum_mul, mul_assoc, hq]
        congr 1
        apply sum_congr rfl
        intro l hl
        have hsplit : ρ ^ j = ρ ^ l * ρ ^ (j - l) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hl))]
        rw [hsplit, ← hq (j - l), inv_pow]
        field_simp [pow_ne_zero l hρ]
  change ρ * (v (j + 1) - v j) = _
  simp only [mul_sub, sum_sub_distrib, add_mul, sub_mul, ← sum_mul]
  rw [hnorm]
  ring

/-- Half-rate relaxation of a causal density on subtracting its characteristic
drift, at any multiplier of modulus at least `R`. -/
theorem density_halfRate_of_characteristic_error {q : ℕ → ℂ} {a : ℕ → ℂ}
    {K : ℕ → ℕ → ℂ} {ρ : ℂ} {A E η : ℝ}
    (hρ : rootRadius ≤ ‖ρ‖) (hA : 0 ≤ A) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (hzero : q 0 = 1)
    (hrec : ∀ j, q (j + 1) = a j * q j + ∑ l ∈ range (j + 1), K j l * q (j - l))
    (hK : ∀ j l, l ≤ j → ‖K j l‖ ≤ A * η * decay (3 / 4) ^ l)
    (herror : ∀ j, ‖a j + (∑ l ∈ range (j + 1), K j l * (ρ⁻¹) ^ l) - ρ‖ ≤
      E * η * decay (1 / 2) ^ j)
    (hsmall : η * (E / rootRadius / (1 - decay (1 / 2)) +
      (A / rootRadius) / ((1 - decay (1 / 2)) *
        (1 - (decay (3 / 4) / rootRadius) / decay (1 / 2)))) ≤ 1 / 2)
    (hampl : (2 * (E / rootRadius) * η) / (1 - decay (1 / 2)) ≤ 1 / 2) :
    ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ (2 * (E / rootRadius) * η) / (1 - decay (1 / 2)) ∧
      ∃ e : ℕ → ℂ, ∀ j, q j = b * ρ ^ j * (1 + e j) ∧
        ‖e j‖ ≤ 2 * ((2 * (E / rootRadius) * η) * decay (1 / 2) ^ j / (1 - decay (1 / 2))) := by
  let v (j : ℕ) := q j / ρ ^ j
  have hρpos := rootRadius_pos.trans_le hρ
  have hρnz := norm_pos_iff.mp hρpos
  have hv (j : ℕ) : q j = v j * ρ ^ j := (div_mul_cancel₀ _ (pow_ne_zero _ hρnz)).symm
  have hv0 : v 0 = 1 := by simp [v, hzero]
  have hs : 0 < decay (3 / 4) / rootRadius := div_pos (decay_pos _) rootRadius_pos
  have hstep (j : ℕ) :
      ‖v (j + 1) - v j‖ ≤ (E / rootRadius) * η * decay (1 / 2) ^ j * ‖v j‖ +
        (A / rootRadius) * η * ∑ l ∈ range (j + 1),
          (decay (3 / 4) / rootRadius) ^ l * ‖v (j - l) - v j‖ := by
    have hid := density_normalized_recursion hρnz hrec j
    change ρ * (v (j + 1) - v j) = _ at hid
    have hbound :
        rootRadius * ‖v (j + 1) - v j‖ ≤ E * η * decay (1 / 2) ^ j * ‖v j‖ +
          A * η * ∑ l ∈ range (j + 1),
            (decay (3 / 4) / rootRadius) ^ l * ‖v (j - l) - v j‖ := by
      calc
        _ ≤ ‖ρ‖ * ‖v (j + 1) - v j‖ :=
          mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
        _ = _ := (norm_mul ..).symm
        _ ≤ _ := by
          rw [hid]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (herror j) (norm_nonneg _)
          · refine (norm_sum_le _ _).trans ?_
            rw [mul_sum]
            apply sum_le_sum
            intro l hl
            rw [norm_mul]
            have hterm : ‖K j l * (ρ⁻¹) ^ l‖ ≤
                A * η * (decay (3 / 4) / rootRadius) ^ l := by
              rw [norm_mul, norm_pow]
              have hi : ‖ρ⁻¹‖ ≤ rootRadius⁻¹ := by
                rw [norm_inv]
                exact inv_anti₀ rootRadius_pos hρ
              calc
                _ ≤ (A * η * decay (3 / 4) ^ l) * rootRadius⁻¹ ^ l :=
                  mul_le_mul (hK j l (Nat.lt_succ_iff.mp (mem_range.mp hl)))
                    (pow_le_pow_left₀ (norm_nonneg _) hi _) (by positivity)
                    (by positivity [decay_pos (3 / 4)])
                _ = _ := by rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_right hterm (norm_nonneg _)).trans_eq (by ring)
    calc
      _ ≤ (E * η * decay (1 / 2) ^ j * ‖v j‖ + A * η *
          ∑ l ∈ range (j + 1), (decay (3 / 4) / rootRadius) ^ l * ‖v (j - l) - v j‖) /
          rootRadius := by
        apply (le_div_iff₀ rootRadius_pos).mpr
        rwa [mul_comm]
      _ = _ := by ring
  exact density_factorization_of_increments halfRate_lt_one hampl hv0 hv
    (density_increments_le halfRate_pos halfRate_lt_one hs.le memory_div_rootRadius_lt_halfRate
      (div_nonneg hE rootRadius_pos.le) (div_nonneg hA rootRadius_pos.le) hη hsmall hv0 hstep)

end TiltedIsing.Impl.Reference.Packet7R1
