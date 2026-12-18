-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Increment contraction after extracting the one-source multiplier -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The normalized density obeys a recursion in differences. A uniform
successive-increment estimate controls both its amplitude and its lagged
differences. -/
theorem density_increments_le {v : ℕ → ℂ} {r s A B η : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 ≤ s) (hsr : s < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hsmall : η * (A / (1 - r) + B / ((1 - r) * (1 - s / r))) ≤ 1 / 2)
    (hzero : v 0 = 1)
    (hstep : ∀ j, ‖v (j + 1) - v j‖ ≤ A * η * r ^ j * ‖v j‖ +
      B * η * ∑ l ∈ range (j + 1), s ^ l * ‖v (j - l) - v j‖) :
    ∀ j, ‖v (j + 1) - v j‖ ≤ (2 * A * η) * r ^ j := by
  have hM : 0 ≤ 2 * A * η := by positivity
  have hd : 0 < 1 - r := by linarith
  have hc : 0 < 1 - s / r := sub_pos.mpr ((div_lt_one hr).mpr hsr)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hdist (i : ℕ) (hi : i ≤ j) :
        ‖v i - v j‖ ≤ (2 * A * η) * r ^ i / (1 - r) := by
      rw [← dist_eq_norm]
      exact dist_le_of_increments v hM hr.le hr₁ hi (fun n _ hn => by
        rw [dist_comm, dist_eq_norm]
        exact ih n hn)
    have hvj : ‖v j‖ ≤ 1 + (2 * A * η) / (1 - r) := by
      calc
        ‖v j‖ = ‖v 0 + (v j - v 0)‖ := by rw [add_comm, sub_add_cancel]
        _ ≤ ‖v 0‖ + ‖v j - v 0‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [hzero, norm_one, norm_sub_rev]
          simpa [hzero] using add_le_add (b := (1 : ℝ)) le_rfl (hdist 0 (Nat.zero_le j))
    have hsum : (∑ l ∈ range (j + 1), s ^ l * ‖v (j - l) - v j‖) ≤
        ((2 * A * η) / (1 - r)) * (r ^ j / (1 - s / r)) := by
      calc
        _ ≤ ∑ l ∈ range (j + 1), ((2 * A * η) / (1 - r)) *
              (s ^ l * r ^ (j - l)) := by
          apply sum_le_sum
          intro l _
          calc
            _ ≤ s ^ l * ((2 * A * η) * r ^ (j - l) / (1 - r)) :=
              mul_le_mul_of_nonneg_left (hdist _ (Nat.sub_le ..)) (pow_nonneg hs _)
            _ = _ := by ring
        _ = ((2 * A * η) / (1 - r)) *
              (∑ l ∈ range (j + 1), s ^ (j - l) * r ^ l) := by
          rw [← mul_sum]
          have he := sum_range_reflect (fun l => s ^ (j - l) * r ^ l) (j + 1)
          refine congrArg (((2 * A * η) / (1 - r)) * ·) ?_
          rw [← he]
          apply sum_congr rfl
          intro l hl
          have hl' : l ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hl)
          have hinv : j - (j + 1 - 1 - l) = l := by omega
          rw [hinv, Nat.add_sub_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_convolution_le hr hs hsr j)
          (div_nonneg hM hd.le)
    calc
      _ ≤ A * η * r ^ j * (1 + (2 * A * η) / (1 - r)) +
          B * η * (((2 * A * η) / (1 - r)) * (r ^ j / (1 - s / r))) :=
        (hstep j).trans (add_le_add (mul_le_mul_of_nonneg_left hvj (by positivity))
          (mul_le_mul_of_nonneg_left hsum (mul_nonneg hB hη)))
      _ = A * η * r ^ j + (η * (A / (1 - r) + B / ((1 - r) * (1 - s / r)))) *
          ((2 * A * η) * r ^ j) := by rw [div_mul_eq_div_div]; ring
      _ ≤ A * η * r ^ j + (1 / 2) * ((2 * A * η) * r ^ j) := by gcongr
      _ = _ := by ring

/-- Geometric increments of the normalized sequence give a nonzero amplitude
and a relative error with the same rate. -/
theorem density_factorization_of_increments {q v : ℕ → ℂ} {ρ : ℂ} {r M : ℝ}
    (hr : r < 1) (hM : M / (1 - r) ≤ 1 / 2) (hzero : v 0 = 1)
    (hq : ∀ j, q j = v j * ρ ^ j)
    (hstep : ∀ j, ‖v (j + 1) - v j‖ ≤ M * r ^ j) :
    ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ M / (1 - r) ∧
      ∃ e : ℕ → ℂ, ∀ j,
        q j = b * ρ ^ j * (1 + e j) ∧ ‖e j‖ ≤ 2 * (M * r ^ j / (1 - r)) := by
  obtain ⟨b, _, hb⟩ := exists_limit_of_increments v hr (fun j => by
    rw [dist_comm, dist_eq_norm]
    exact hstep j)
  have hclose : ‖b - 1‖ ≤ M / (1 - r) := by
    simpa [hzero, dist_eq_norm, norm_sub_rev] using hb 0
  have hnorm : (1 / 2 : ℝ) ≤ ‖b‖ := by
    have htri := norm_add_le b (1 - b)
    rw [add_comm b, sub_add_cancel, norm_one, norm_sub_rev] at htri
    linarith
  have hb₀ : b ≠ 0 := by
    intro he
    rw [he, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨b, hb₀, hclose, fun j => (v j - b) / b, fun j => ⟨?_, ?_⟩⟩
  · rw [hq]
    field_simp
    ring
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hb₀)]
    have hh : ‖v j - b‖ ≤ M * r ^ j / (1 - r) := by
      simpa [dist_eq_norm] using hb j
    calc
      _ ≤ _ := hh
      _ = (2 * (M * r ^ j / (1 - r))) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by linarith [norm_nonneg (v j - b)])

end TiltedIsing.Impl.Reference.Packet7R1
