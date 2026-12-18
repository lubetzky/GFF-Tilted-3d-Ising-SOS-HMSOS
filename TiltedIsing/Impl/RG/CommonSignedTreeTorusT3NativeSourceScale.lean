-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRooted
import Mathlib.Tactic

/-! # Dyadic summation at the source-bearing native stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceDyadicWeight_half (j : ℕ) :
    dyadicWeight (1 / 2) j = (dyadicScale j) ^ (1 / 2 : ℝ) := by
  rw [dyadicWeight_eq_rpow, dyadicScale_eq_rpow, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  ring

/-- The UV finite-size mark and the sum of regular finite-size marks
are bounded simultaneously at order (N^{-1/2}). The constant is
chosen before the number of scales or the torus size. -/
theorem physicalT3_sourceWindingBudget (s₀ c : ℝ) (hs₀ : 0 < s₀) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℝ), 0 < n → ∀ J : ℕ,
      let term := dyadicSourceTerm (1 / 2) c (n * s₀)
      term 0 ≤ K * n ^ (-(1 / 2) : ℝ) ∧
        (∑ j ∈ Finset.range J, term j) ≤ K * n ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := eq_dyadic_source_sum (1 / 2) c (by norm_num) hc
  refine ⟨max C 0 * s₀ ^ (-(1 / 2) : ℝ), by positivity, ?_⟩
  intro n hn J term
  have hn₀ : 0 ≤ n * s₀ := by positivity
  have hnn j : 0 ≤ term j := by dsimp [term, dyadicSourceTerm, dyadicWeight]; positivity
  have hmajor j : term j ≤ Real.exp ((j : ℝ) * -(Real.log 2 / 2)) := by
    have he : Real.exp (-c * Real.sqrt (dyadicScale j * (n * s₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.sqrt_nonneg _))
    change Real.exp (-((1 / 2 * (j : ℝ)) * Real.log 2)) * _ ≤ _
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) he).trans_eq (by congr 1 <;> ring)
  have hrate : -(Real.log 2 / 2) < 0 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hsum : Summable term :=
    (Real.summable_exp_nat_mul_iff.mpr hrate).of_nonneg_of_le hnn hmajor
  have hbound : ∑' j, term j ≤ (max C 0 * s₀ ^ (-(1 / 2) : ℝ)) * n ^ (-(1 / 2) : ℝ) := by
    refine (hC (n * s₀) hn₀).trans ?_
    rw [polyDecay_eq_rpow _ _ hn₀]
    calc
      _ ≤ max C 0 * (1 + n * s₀) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * (n * s₀) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith) (by norm_num)) (le_max_right _ _)
      _ = _ := by rw [Real.mul_rpow hn.le hs₀.le]; ring
  exact ⟨(hsum.le_tsum 0 fun j _ => hnn j).trans hbound,
    (hsum.sum_le_tsum _ fun j _ => hnn j).trans hbound⟩

/-- The terminal half-power and the omitted planar three-quarter tail
both fit the (N^{-1/2}) budget on the same stopping scale. -/
theorem physicalT3_sourceStopScale {s₀ n hi : ℝ} {J : ℕ}
    (hs₀ : 0 < s₀) (hn : 0 < n)
    (hStop : n * (s₀ * dyadicScale J) ≤ hi) :
    (s₀ * dyadicScale J) ^ (1 / 2 : ℝ) ≤ hi ^ (1 / 2 : ℝ) * n ^ (-(1 / 2) : ℝ) ∧
      (2 : ℝ) ^ (-(3 : ℝ) * (J : ℝ) / 4) ≤
        (hi / s₀) ^ (1 / 2 : ℝ) * n ^ (-(1 / 2) : ℝ) := by
  have hs : 0 < dyadicScale J := Real.exp_pos _
  have hpow (x B : ℝ) (hx : 0 ≤ x) (h : n * x ≤ B) :
      x ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) * n ^ (-(1 / 2) : ℝ) := by
    have hb : x ≤ B / n := (le_div_iff₀ hn).mpr (by rwa [mul_comm])
    have hB : 0 ≤ B := (mul_nonneg hn.le hx).trans h
    exact (Real.rpow_le_rpow hx hb (by norm_num)).trans_eq (by
      rw [div_eq_mul_inv, Real.mul_rpow hB (inv_nonneg.mpr hn.le), Real.inv_rpow hn.le,
        Real.rpow_neg hn.le])
  refine ⟨hpow _ _ (by positivity) hStop, ?_⟩
  have hd : n * dyadicScale J ≤ hi / s₀ :=
    (le_div_iff₀ hs₀).mpr (by convert hStop using 1; ring)
  have hp : (2 : ℝ) ^ (-(3 : ℝ) * (J : ℝ) / 4) ≤ dyadicWeight (1 / 2) J := by
    rw [dyadicWeight_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) J])
  rw [sourceDyadicWeight_half] at hp
  exact hp.trans (hpow _ _ hs.le hd)

end TiltedIsing.Impl.RG.Packet3
