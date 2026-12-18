-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAddressActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryCount

import Mathlib.Tactic

/-! # The two slot choices in the tagged inherited branch sum -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary label activity in the canonical count is supplied by
the earlier cutoff occurrence mass. This equality applies to ordinary,
marked, and endpoint-restricted inputs with the same pivot slices. -/
theorem Item5OrdinaryRow.wickSineLabelActivity_eq_mass_of_finite
    (A : Item5OrdinaryRow → ENNReal) (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hA : mass A κ b s s < ⊤) :
    wickSineLabelActivity b s (fun f => match f with
      | 0 | 1 => fun _ => 0
      | n + 2 => fun l => (slice A κ s (n := n + 1) l).toReal) = mass A κ b s s := by
  rw [← tsum_degreeSliceMass A κ b s]
  unfold wickSineLabelActivity
  apply tsum_congr
  intro n
  have hval (l : Fin (n + 2) → JetLeg) :
      ENNReal.ofReal (slice A κ s (n := n + 1) l).toReal = slice A κ s l :=
    ENNReal.ofReal_toReal (slice_lt_top_of_mass_lt_top A hb hs hA (Nat.succ_ne_zero n) l).ne
  simp only [hval, degreeSliceMass, tsum_fintype, Nat.cast_add, Nat.cast_ofNat]

/-- When the changed child and the tagged sibling are distinct, their
ordered slot choices cancel the two arity denominators. This sums the
same canonical branching reserve as the single-tag envelope. The
bound keeps both activities even when one is zero. -/
theorem item5_ordinaryBranch_distinctTag_series_le (lam x m q : ℝ)
    (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 ≤ m) (hq : 0 ≤ q) (hsmall : lam * x ≤ 1) :
    (∑' r : ℕ, ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
          (ENNReal.ofReal m * ENNReal.ofReal q * ENNReal.ofReal x ^ r))) ≤
      ENNReal.ofReal (2 * lam * m * q) := by
  have hpoint (r : ℕ) :
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ) * (m * q * x ^ r)) ≤
        (lam * m * q) * (1 / 2 : ℝ) ^ r := by
    have he :
        (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
          (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ) * (m * q * x ^ r)) =
          (lam * x) ^ r * ((lam * m * q) * (1 / 2 : ℝ) ^ r) := by
      push_cast
      simp only [pow_add, pow_one, mul_pow, div_pow, one_pow]
      field_simp
      ring
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (mul_nonneg hlam hx) hsmall)
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal ((lam * m * q) * (1 / 2 : ℝ) ^ r) := by
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ m * q),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpoint r)
    _ = ENNReal.ofReal (lam * m * q) * ∑' r : ℕ, (2⁻¹ : ENNReal) ^ r := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _ = _ := by
      rw [ENNReal.tsum_geometric_two, show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end TiltedIsing.Impl.RG.Packet3
